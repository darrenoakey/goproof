// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2023 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/parser/MacroExpander.scala

package silver

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
)

// MacroException is raised when a macro call cannot be expanded.
type MacroException struct {
	rt.Throwable
	msg string
	pos rt.Tuple2[Position, Position]
}

func NewMacroException(msg string, pos rt.Tuple2[Position, Position]) *MacroException {
	// the Scala class extends Exception without passing a message, so getMessage is null
	return &MacroException{Throwable: rt.NewThrowable("viper.silver.parser.MacroException", ""), msg: msg, pos: pos}
}
func (e *MacroException) Msg() string                         { return e.msg }
func (e *MacroException) Pos() rt.Tuple2[Position, Position] { return e.pos }

func (e *MacroException) String() string         { return e.Error() }
func (*MacroException) ProductPrefix() string    { return "MacroException" }
func (e *MacroException) ProductElements() []any { return []any{e.msg, e.pos} }

// MacroApp abstracts over the several node kinds that can represent a macro application
// (the Scala local case class MacroApp(node, arguments, macroDefinition)).
type MacroApp struct {
	node            PNode
	arguments       rt.Option[[]PExp]
	macroDefinition *PDefine
}

// insideMagicWandContext is the local case class InsideMagicWandContext(inside: Boolean = false).
type insideMagicWandContext struct{ inside bool }

// ReplaceContext is the case class ReplaceContext(paramToArgMap, boundVars).
type ReplaceContext struct {
	paramToArgMap rt.Map[string, PExp]
	boundVars     rt.Set[string]
}

func NewReplaceContext(paramToArgMap rt.Map[string, PExp], boundVars rt.Set[string]) *ReplaceContext {
	return &ReplaceContext{paramToArgMap: paramToArgMap, boundVars: boundVars}
}
func (c *ReplaceContext) ParamToArgMap() rt.Map[string, PExp] { return c.paramToArgMap }
func (c *ReplaceContext) BoundVars() rt.Set[string]           { return c.boundVars }
func (*ReplaceContext) ProductPrefix() string                 { return "ReplaceContext" }
func (c *ReplaceContext) ProductElements() []any {
	return []any{c.paramToArgMap, c.boundVars}
}

// MacroExpanderT is the object MacroExpander.
type MacroExpanderT struct{ _ byte }

var MacroExpander = &MacroExpanderT{}

// ExpandDefines expands the macros of a PProgram.
//
// @param p PProgram with macros to be expanded
// @return PProgram with expanded macros
func (me *MacroExpanderT) ExpandDefines(p *PProgram) *PProgram {
    // Original initProperties before actual report Buffer and macros.
    if sourcePProgramMarked(p){
        if !sourcePNodeInitProperties(p){panic(SourceAnnotationInfoUnavailable{Stage:"actual source macro PNode initProperties"})}
        reports:=sourceResolverEmptyBuffer[ParseReport]()
        _=reports
        owner,known:=sourcePProgramFields(p);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source macro program fields"})}
        macros:=owner.macros
        if macros.IsEmpty(){
            involves,known:=sourceMacroMayInvolve(p);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source macro mayInvolveMacros"})}
            if !involves{return p}
        }
        panic(SourceAnnotationInfoUnavailable{Stage:"actual source macro expansion collection owner held"})
    }
    // Existing ordinary path remains native.
    p.InitProperties()
    var reports []ParseReport
	globalMacros := p.Macros()

	// Skip expansion if there is nothing to expand
	if len(globalMacros) == 0 && !me.mayInvolveMacros(p) {
		return p
	}

	// Collect names to check for and avoid clashes
	globalNamesWithoutMacros := rt.SetOf(rt.Concat(
		rt.Map1(p.Domains(), func(d *PDomain) string { return d.Idndef().Name() }),
		rt.Map1(p.Functions(), func(f *PFunction) string { return f.Idndef().Name() }),
		rt.Map1(p.Predicates(), func(f *PPredicate) string { return f.Idndef().Name() }),
		rt.Map1(p.Methods(), func(m *PMethod) string { return m.Idndef().Name() }),
	)...)

	// Check if all macros names are unique
	uniqueMacroNames := map[string]Position{}
	for _, define := range globalMacros {
		if _, ok := uniqueMacroNames[define.Idndef().Name()]; ok {
			reports = append(reports, NewParseError(fmt.Sprintf("another macro named `%s` already exists at %s",
				define.Idndef().Name(), rt.Str(uniqueMacroNames[define.Idndef().Name()])), define.ErrorPosition()))
		} else {
			uniqueMacroNames[define.Idndef().Name()] = define.ErrorPosition()
		}
	}

	// Check if macros names aren't already taken by other identifiers
	for _, name := range globalNamesWithoutMacros.ToSeq() {
		if pos, ok := uniqueMacroNames[name]; ok {
			reports = append(reports, NewParseError(fmt.Sprintf("the macro name `%s` has already been used by another identifier", name), pos))
		}
	}

	// Check if macros are defined in the right place
	StrategyBuilder.ContextVisitor[PNode, insideMagicWandContext](func(n PNode, c *ContextC[PNode, insideMagicWandContext]) *ContextC[PNode, insideMagicWandContext] {
		switch d := n.(type) {
		case *PPackageWand:
			return c.UpdateContext(insideMagicWandContext{true})
		case *PDefine:
			if c.C().inside {
				reports = append(reports, NewParseError("macros cannot be defined inside magic wands proof scripts", d.ErrorPosition()))
			}
			return c
		default:
			return c
		}
	}, insideMagicWandContext{false}).Execute(p)

	// Check if all macro parameters are used in the body
	allParametersUsedInBody := func(define *PDefine) rt.Option[*ParseWarning] {
		replacer, freeVars := me.MakeReplacer()
		// Execute with empty replacer, thus no variables will be replaced but freeVars will be filled
		replacer.Execute(define)
		parameters := rt.SetOf(macroExpander_parameterNames(define)...)
		nonUsedParameter := parameters.Filter(func(s string) bool { return !freeVars.Contains(s) })

		if nonUsedParameter.NonEmpty() {
			return rt.Some(NewParseWarning(fmt.Sprintf("in macro `%s`, the following parameters were defined but not used: %s",
				define.Idndef().Name(), strings.Join(nonUsedParameter.ToSeq(), ", ")), define.ErrorPosition()))
		}
		return rt.None[*ParseWarning]()
	}

	for _, d := range globalMacros {
		if w := allParametersUsedInBody(d); w.IsDefined() {
			reports = append(reports, w.Get())
		}
	}

	linearizeMethod := func(method *PMethod) *PMethod {
		type blockStmts = *PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]]
		var linearizeSeqOfNestedStmt func(ss blockStmts) blockStmts
		linearizeSeqn := func(s *PSeqn) *PSeqn {
			return NewPSeqn(linearizeSeqOfNestedStmt(s.Ss()), s.Pos())
		}
		var linearizeIf func(i *PIf) *PIf
		linearizeIf = func(i *PIf) *PIf {
			if !i.Els().IsDefined() {
				return NewPIf(i.Keyword(), i.Cond(), linearizeSeqn(i.Thn()), rt.None[PIfContinuation](), i.Pos())
			}
			switch ei := i.Els().Get().(type) {
			case *PIf:
				return NewPIf(i.Keyword(), i.Cond(), linearizeSeqn(i.Thn()), rt.Some[PIfContinuation](linearizeIf(ei)), i.Pos())
			case *PElse:
				return NewPIf(i.Keyword(), i.Cond(), linearizeSeqn(i.Thn()),
					rt.Some[PIfContinuation](NewPElse(ei.K(), linearizeSeqn(ei.Els()), ei.Pos())), i.Pos())
			default:
				panic(rt.NewMatchError(i.Els().Get()))
			}
		}
		linearizeSeqOfNestedStmt = func(ss blockStmts) blockStmts {
			var stmts []rt.Tuple2[PStmt, *ND[rt.Option[*PReserved]]]
			for _, p := range rt.Zip(ss.Inner().ToSeq(), ss.Inner().Delimiters()) {
				n, s := p.F1, p.F2
				switch m := n.(type) {
				case *PMacroSeqn:
					lin := linearizeSeqOfNestedStmt(m.Ss())
					stmts = append(stmts, rt.Zip(lin.Inner().ToSeq(), lin.Inner().Delimiters())...)
				case *PSeqn:
					stmts = append(stmts, rt.T2[PStmt, *ND[rt.Option[*PReserved]]](linearizeSeqn(m), s))
				case *PIf:
					stmts = append(stmts, rt.T2[PStmt, *ND[rt.Option[*PReserved]]](linearizeIf(m), s))
				case *PWhile:
					stmts = append(stmts, rt.T2[PStmt, *ND[rt.Option[*PReserved]]](NewPWhile(m.Keyword(), m.Cond(), m.Invs(), linearizeSeqn(m.Body()), m.Pos()), s))
				default:
					stmts = append(stmts, rt.T2[PStmt, *ND[rt.Option[*PReserved]]](n, s))
				}
			}
			return PGrouped_Update(ss, PDelimitedObj.Apply2(stmts, ss.Inner().Pos()))
		}

		// method.body is the field, because Body() has the result type of the root declaration, Option[PNode]
		body := method.body
		if seqn, ok := method.body.Unpack(); ok {
			body = rt.Some(NewPSeqn(linearizeSeqOfNestedStmt(seqn.Ss()), method.Pos()))
		}

		if !rt.Equal(body, method.body) {
			return NewPMethod(method.Annotations(), method.Keyword(), method.Idndef(), method.TypedArgs(), method.Returns(),
				method.Pres(), method.Posts(), body, method.Pos())
		}
		return method
	}

	var doExpandDefinesAll func(program *PProgram, reports *[]ParseReport) *PProgram
	doExpandDefinesAll = func(program *PProgram, reports *[]ParseReport) *PProgram {
		newImported := rt.Map1(program.Imported(), func(imp *PProgram) *PProgram {
			return doExpandDefinesAll(imp, &[]ParseReport{})
		})

		type expandResult struct {
			members []PMember
			err     *MacroException
		}
		res := rt.TryCatch(func() expandResult {
			newMembers := rt.Map1(program.Members(), func(m PMember) PMember {
				switch n := m.(type) {
				case *PDomain:
					return MacroExpander_DoExpandDefines(globalMacros, n, p)
				case *PFunction:
					return MacroExpander_DoExpandDefines(globalMacros, n, p)
				case *PPredicate:
					return MacroExpander_DoExpandDefines(globalMacros, n, p)
				case *PMethod:
					// Collect local macro definitions
					localMacros := PNode_DeepCollect[*PDefine](n, func(x PNode) (*PDefine, bool) {
						d, ok := x.(*PDefine)
						return d, ok
					})

					for _, d := range localMacros {
						if w := allParametersUsedInBody(d); w.IsDefined() {
							*reports = append(*reports, w.Get())
						}
					}

					// Remove local macro definitions from method
					var methodWithoutMacros *PMethod = n
					if len(localMacros) != 0 {
						methodWithoutMacros = rt.As[*PMethod](StrategyBuilder.Slim[PNode](func(x PNode) (PNode, bool) {
							if mac, ok := x.(*PDefine); ok {
								return NewPSkip(mac.Pos()), true
							}
							return x, false
						}, Traverse.TopDown()).Execute(n))
					}

					expanded := MacroExpander_DoExpandDefines(append(append([]*PDefine{}, localMacros...), globalMacros...), methodWithoutMacros, p)
					// linearizeMethod only flattens blocks that macro expansion introduces
					if rt.Same(expanded, methodWithoutMacros) {
						return expanded
					}
					return linearizeMethod(expanded)
				default:
					return m
				}
			})
			return expandResult{members: newMembers}
		}, func(err error) (expandResult, bool) {
			if me, ok := err.(*MacroException); ok {
				return expandResult{err: me}, true
			}
			return expandResult{}, false
		}, nil)

		if res.err != nil {
			pos := res.err.Pos()
			var location Position = pos.F1
			for _, p := range []rt.Tuple2[Position, Position]{pos, program.Pos()} {
				start, startOk := p.F1.(*FilePosition)
				end, endOk := p.F2.(*FilePosition)
				if startOk && endOk {
					location = SourcePositionObj.Apply2(start.File(), start, end)
					break
				}
			}
			errs := append(append([]ParseReport{}, program.LocalErrors()...), *reports...)
			errs = append(errs, NewParseError(res.err.Msg(), location))
			return NewPProgram(newImported, program.Members(), program.Pos(), errs, program.Offsets(), program.RawProgram())
		}
		return NewPProgram(newImported, res.members, program.Pos(),
			append(append([]ParseReport{}, program.LocalErrors()...), *reports...), program.Offsets(), program.RawProgram())
	}

	return doExpandDefinesAll(p, &reports)
}

// MacroExpander_DoExpandDefines expands all macro calls in a subtree of the program's AST.
// Generic: Go methods cannot take type parameters, so this is a package function (ledger: `object` member, generic `T`).
//
// @param macros   All macros that can be called in the subtree
// @param subtree  The root the subtree whose macro calls will be expanded
// @param program  Root of the AST representing the program which includes 'subtree'
// @return         The same subtree with all macro calls expanded
func MacroExpander_DoExpandDefines[T PNode](macros []*PDefine, subtree T, program *PProgram) T {
	// Store the replacements from normal variable to freshly generated variable
	renamesMap := map[string]string{}
	scopeAtMacroCall := rt.EmptySet[string]()
	scopeOfExpandedMacros := map[PScope]*rt.MutSet[string]{}
	var currentMacroScope PScope

	scope := func() rt.Set[string] {
		if s, ok := scopeOfExpandedMacros[currentMacroScope]; ok {
			return scopeAtMacroCall.Union(s.ToSet())
		}
		return scopeAtMacroCall
	}

	// If several macros have the same name, the first one in `macros` is used
	macrosByName := map[string]*PDefine{}
	for _, m := range macros {
		if _, ok := macrosByName[m.Idndef().Name()]; !ok {
			macrosByName[m.Idndef().Name()] = m
		}
	}

	// Optionally get a macro from its name
	getMacro := func(name PIdnUse) rt.Option[*PDefine] {
		if m, ok := macrosByName[name.Name()]; ok {
			return rt.Some(m)
		}
		return rt.None[*PDefine]()
	}
	// Handy method to get a macro from its name string
	getMacroByName := func(name PIdnUse) *PDefine {
		if mac := getMacro(name); mac.IsDefined() {
			return mac.Get()
		}
		panic(NewMacroException(fmt.Sprintf("macro `%s` used but not present in scope", name.Name()), name.Pos()))
	}
	// Optionally get a macro from its name, any macros matched should not have parameters
	getMacroPlain := func(name PIdnUse) rt.Option[*PDefine] { return getMacro(name) }

	// Skip any macro without parameters since we want to replace just the `PIdnRef` of the call,
	// not the whole `PCall` itself.
	getMacroArgs := func(call *PCall) rt.Option[*PDefine] {
		if !call.TypeAnnotated().IsDefined() {
			m := getMacro(call.Idnref())
			if m.IsDefined() && m.Get().Parameters().IsDefined() {
				return m
			}
			return rt.None[*PDefine]()
		}
		return rt.None[*PDefine]()
	}

	// Fresh names for variables introduced by macro bodies
	namesToNumbers := map[string]int{}
	getFreshVarName := func(name string) string {
		number := 0
		if n, ok := namesToNumbers[name]; ok {
			number = n + 1
		}
		freshVarName := func(name string, number int) string { return fmt.Sprintf("%s$%d", name, number) }
		for scope().Contains(freshVarName(name, number)) {
			number++
		}
		namesToNumbers[name] = number
		return freshVarName(name, number)
	}

	// Create a map that maps the formal parameters to the actual arguments of a macro call
	mapParamsToArgs := func(params rt.Option[[]*PDefineParam], args rt.Option[[]PExp]) rt.Map[string, PExp] {
		return macroExpander_mapParamsToArgs(params, args)
	}

	matchOnMacroCall := func(n PNode) (MacroApp, bool) {
		// Macro references in statement position (without arguments)
		if assign, ok := n.(*PAssign); ok && !assign.Op().IsDefined() {
			if idnuse, ok := assign.Rhs().(*PIdnUseExp); ok && getMacroPlain(idnuse.Idnref()).IsDefined() {
				return MacroApp{assign, rt.None[[]PExp](), getMacroPlain(idnuse.Idnref()).Get()}, true
			}
			// Macro references in statement position (with arguments)
			if app, ok := assign.Rhs().(*PCall); ok && getMacroArgs(app).IsDefined() {
				return MacroApp{assign, rt.Some(app.Args()), getMacroArgs(app).Get()}, true
			}
		}
		// Macro references in type position (without arguments)
		if typ, ok := n.(*PDomainType); ok && !typ.Args().IsDefined() && getMacroPlain(typ.Domain()).IsDefined() {
			return MacroApp{typ, rt.None[[]PExp](), getMacroPlain(typ.Domain()).Get()}, true
		}
		// Macro references in type position (with arguments)
		if app, ok := n.(*PMacroType); ok {
			return MacroApp{app, rt.Some(app.Use().Args()), getMacroByName(app.Use().Idnref())}, true
		}
		// Other macro refs (without arguments)
		if idnuse, ok := n.(PIdnUse); ok && getMacroPlain(idnuse).IsDefined() {
			return MacroApp{idnuse, rt.None[[]PExp](), getMacroPlain(idnuse).Get()}, true
		}
		if idnuse, ok := n.(*PIdnUseExp); ok && getMacroPlain(idnuse.Idnref()).IsDefined() {
			return MacroApp{idnuse, rt.None[[]PExp](), getMacroPlain(idnuse.Idnref()).Get()}, true
		}
		// Other macro refs (with arguments)
		if app, ok := n.(*PCall); ok && getMacroArgs(app).IsDefined() {
			return MacroApp{app, rt.Some(app.Args()), getMacroArgs(app).Get()}, true
		}
		return MacroApp{}, false
	}

	var detectCyclicMacros func(start PNode, seen map[string]*PDefine)
	detectCyclicMacros = func(start PNode, seen map[string]*PDefine) {
		start.Visit(func(n PNode) (struct{}, bool) {
			app, ok := matchOnMacroCall(n)
			if !ok {
				return struct{}{}, false
			}
			macroDefinition := app.macroDefinition
			name := macroDefinition.Idndef().Name()
			if macroDef, found := seen[name]; found {
				panic(NewMacroException("Recursive macro declaration found: "+macroDef.Idndef().Name(), macroPos(macroDef.Pos())))
			}
			next := make(map[string]*PDefine, len(seen)+1)
			for k, v := range seen {
				next[k] = v
			}
			next[name] = macroDefinition
			detectCyclicMacros(macroDefinition.Inner().SeqnOrExp(), next)
			return struct{}{}, true
		})
	}

	detectCyclicMacros(subtree, map[string]*PDefine{})

	// Skip expansion if there is nothing to expand
	var root PNode = subtree
	expansionNeeded := Visitor.ExistsDefined[PNode, struct{}](root, PNodeObj.CallSubnodes, func(n PNode) (struct{}, bool) {
		if _, ok := matchOnMacroCall(n); ok || macroExpander_expanderHandlesWithoutMacro(n) {
			return struct{}{}, true
		}
		return struct{}{}, false
	})
	if !expansionNeeded {
		return subtree
	}

	// Strategy to rename variables declared in macro's body if their names are already used in
	// the scope where the macro is being expanded, avoiding name clashes (hygienic macro expansion)
	renamer := StrategyBuilder.Slim[PNode](func(n PNode) (PNode, bool) {
		// Variable declared: either local or bound
		if varDecl, ok := n.(*PIdnDef); ok {
			// If variable name is already used in scope
			if scope().Contains(varDecl.Name()) {
				// Rename variable
				freshVarName := getFreshVarName(varDecl.Name())
				// Update scope
				scopeOfExpandedMacros[currentMacroScope].Add(freshVarName)
				renamesMap[varDecl.Name()] = freshVarName
				// Create a variable with new name to substitute the previous one
				return NewPIdnDef(freshVarName, varDecl.Pos()), true
			}
			// Update scope
			scopeOfExpandedMacros[currentMacroScope].Add(varDecl.Name())
			// Return the same variable
			return varDecl, true
		}
		// Variable used: update variable's name according to its declaration
		// Macro's parameters are not renamed, since they will be replaced by
		// their respective arguments in the following steps (by replacer)
		if varUse, ok := n.(PIdnUse); ok {
			if renamed, found := renamesMap[varUse.Name()]; found {
				return varUse.Rename(renamed), true
			}
		}
		return n, false
	}, Traverse.TopDown())

	replacer, _ := MacroExpander.MakeReplacer()

	// The position of every node inside the macro is the position where the macro is "called"
	var adaptPositions func(body PNode, pos rt.Tuple2[Position, Position]) PNode
	adaptPositions = func(body PNode, pos rt.Tuple2[Position, Position]) PNode {
		children := rt.Map1(body.Children(), func(child any) any {
			if c, ok := child.(PNode); ok {
				return adaptPositions(c, pos)
			}
			return child
		})
		return body.WithChildren(children, rt.Some(pos), false).(PNode)
	}

	// Replace variables in macro body, adapt positions correctly (same line number as macro call)
	replacerOnBody := func(body PNode, paramToArgMap rt.Map[string, PExp], pos rt.Tuple2[Position, Position]) PNode {
		// Duplicate the body of the macro to allow for differing type checks depending on the context
		var replicatedBody PNode = PNode_DeepCopyAll[PNode](body)
		if s, ok := replicatedBody.(*PSeqn); ok {
			replicatedBody = NewPMacroSeqn(s.Ss(), s.Pos())
		}

		// Rename locally bound variables in macro's body
		bodyWithRenamedVars := renamer.Execute(replicatedBody)
		bodyWithRenamedVars = adaptPositions(bodyWithRenamedVars, pos)

		// Create context
		context := NewPartialContextC[PNode](NewReplaceContext(paramToArgMap, rt.EmptySet[string]()), nil)

		// Replace macro's call arguments for every occurrence of its respective parameters in the body
		bodyWithReplacedParams := Strategy_Execute2[PNode](replacer, bodyWithRenamedVars, context)
		bodyWithReplacedParams = adaptPositions(bodyWithReplacedParams, pos)

		// Return expanded macro's body
		return bodyWithReplacedParams
	}

	// Since we're working on a parse AST that is in the process of being rewritten, some nodes don't have
	// their parent node set (or they have it set incorrectly). As a result, n.getEnclosingScope may not
	// work properly. Since we need this functionality, we re-implement it here using information from the
	// context, in particular, the ancestors of the current node.
	customGetEnclosingScope := func(ctx ContextA[PNode], target PNode) rt.Option[PScope] {
		foundTarget := false
		ancestors := ctx.AncestorList()
		for i := len(ancestors) - 1; i >= 0; i-- {
			current := ancestors[i]
			if foundTarget {
				if s, ok := current.(PScope); ok {
					return rt.Some(s)
				}
			} else if rt.Same(current, target) {
				foundTarget = true
			}
		}
		return rt.None[PScope]()
	}

	var allExpandedNamesOfAllSuperScopes func(ctx ContextA[PNode], s PScope)
	allExpandedNamesOfAllSuperScopes = func(ctx ContextA[PNode], s PScope) {
		if names, ok := scopeOfExpandedMacros[s]; ok {
			scopeOfExpandedMacros[currentMacroScope].AddAll(names.ToSeq())
		}
		if outer := customGetEnclosingScope(ctx, s); outer.IsDefined() {
			allExpandedNamesOfAllSuperScopes(ctx, outer.Get())
		}
	}

	var ExpandMacroIfValid func(macroCall PNode, ctx ContextA[PNode]) PNode
	ExpandMacroIfValid = func(macroCall PNode, ctx ContextA[PNode]) PNode {
		app, ok := matchOnMacroCall(macroCall)
		if !ok {
			return macroCall
		}
		call := app.node
		arguments := app.arguments
		macroDefinition := app.macroDefinition
		parameters := macroExpander_paramsSeq(macroDefinition)
		body := macroDefinition.Inner().SeqnOrExp()

		if !arguments.IsDefined() && parameters.IsDefined() {
			// `arguments.isDefined && parameters.isEmpty` cannot happen, we rule this out in `getMacroArgs`
			suggestion := macroDefinition.Parameters().Get().Pretty(rt.EmptyPF[PNode, string]())
			panic(NewMacroException(fmt.Sprintf("macro `%s` is defined with parameters but referenced without, try adding `%s`",
				macroDefinition.Idndef().Name(), suggestion), call.Pos()))
		}
		if !rt.Equal(macroOptLen(arguments), macroOptLen(parameters)) {
			panic(NewMacroException("Number of macro arguments does not match", call.Pos()))
		}

		if !macroExpander_sameKindPair(call, body) {
			expandedType := "Unknown"
			switch body.(type) {
			case PExp:
				expandedType = "Expression"
			case PStmt:
				expandedType = "Statement"
			case PType:
				expandedType = "Type"
			}
			callType := "unknown"
			switch call.(type) {
			case PExp:
				callType = "expression"
			case PStmt:
				callType = "statement"
			case PType:
				callType = "type"
			case *PIdnRef:
				callType = "identifier"
			}
			panic(NewMacroException(fmt.Sprintf("%s macro used in %s position", expandedType, callType), call.Pos()))
		}

		/* TODO: The current unsupported position detection is probably not exhaustive.
		 *       Seems difficult to concisely and precisely match all (il)legal cases, however.
		 */
		if acc, ok := ctx.Parent().(*PAccPred); ok &&
			rt.Same(acc.Amount().Inner().First(), call) && !macroExpander_isLocationAccess(body) {
			panic(NewMacroException("Macro expansion would result in invalid code...\n...occurs in position where a location access is required, but the body is of the form:\n"+rt.Str(body), call.Pos()))
		}
		if _, ok := ctx.Parent().(*PCurPerm); ok && !macroExpander_isLocationAccess(body) {
			panic(NewMacroException("Macro expansion would result in invalid code...\n...occurs in position where a location access is required, but the body is of the form:\n"+rt.Str(body), call.Pos()))
		}

		newNode := rt.TryCatch(func() PNode {
			scopeAtMacroCall = NewNameAnalyser().NamesInScope(program, rt.Some[PNode](macroCall))
			if s, ok := ctx.Parent().(PScope); ok {
				currentMacroScope = s
			} else {
				currentMacroScope = customGetEnclosingScope(ctx, ctx.Parent()).Get()
			}
			if _, ok := scopeOfExpandedMacros[currentMacroScope]; !ok {
				scopeOfExpandedMacros[currentMacroScope] = rt.NewMutSet[string]()
			}

			// If scopeOfExpandedMacros contains superscopes of s, these names are also visible in the current scope,
			// and we have to add them to scopeOfExpandedMacros for the current scope.
			allExpandedNamesOfAllSuperScopes(ctx, currentMacroScope)

			if arguments.IsDefined() {
				for _, a := range arguments.Get() {
					StrategyBuilder.SlimVisitor[PNode](func(id PNode) (struct{}, bool) {
						if idDef, ok := id.(*PIdnDef); ok {
							scopeAtMacroCall = scopeAtMacroCall.Plus(idDef.Name())
						}
						return struct{}{}, true
					}).Execute(a)
				}
			}
			StrategyBuilder.SlimVisitor[PNode](func(id PNode) (struct{}, bool) {
				if idDef, ok := id.(*PIdnDef); ok {
					scopeAtMacroCall = scopeAtMacroCall.Plus(idDef.Name())
				}
				return struct{}{}, true
			}).Execute(root)
			for k := range renamesMap {
				delete(renamesMap, k)
			}
			return replacerOnBody(body, mapParamsToArgs(parameters, arguments), call.Pos())
		}, func(err error) (PNode, bool) {
			if problem, ok := err.(*ParseTreeDuplicationError); ok {
				panic(NewMacroException("Macro expansion would result in invalid code (encountered ParseTreeDuplicationError:)\n"+problem.GetMessage(), call.Pos()))
			}
			return nil, false
		}, nil)

		// The body of the macro might be a PIdnUseExp, but the macro call might be a PIdnRef
		replaced := newNode
		if ref, ok := macroCall.(*PIdnRef); ok {
			r := ref.Replace(newNode)
			if !r.IsDefined() {
				panic(NewMacroException(fmt.Sprintf("macro expansion cannot substitute expression `%s` at %s in non-expression position at %s.",
					newNode.Pretty(rt.EmptyPF[PNode, string]()), rt.Str(newNode.Pos().F1), rt.Str(macroCall.Pos().F1)), macroCall.Pos()))
			}
			replaced = r.Get()
		}
		return ExpandMacroIfValid(replaced, ctx)
	}

	// Strategy that checks if the macro calls are valid and expands them.
	// Requires that macro calls are acyclic
	type expAssignTarget = interface {
		PExp
		PAssignTarget
	}
	expander := StrategyBuilder.Ancestor[PNode](func(p rt.Tuple2[PNode, ContextA[PNode]]) (rt.Tuple2[PNode, ContextA[PNode]], bool) {
		node, ctx := p.F1, p.F2
		// Handles macros on the left hand-side of assignments
		if assign, ok := node.(*PAssign); ok {
			expandedTargets := rt.Map1(assign.Targets().ToSeq(), func(target PAssignTarget) PAssignTarget {
				if call, ok := target.(*PCall); ok {
					if !getMacroArgs(call).IsDefined() {
						panic(NewMacroException("The only calls that can be on the left-hand side of an assignment statement are calls to macros", call.Pos()))
					}
					body := ExpandMacroIfValid(call, ctx)

					// Check if macro's body can be the left-hand side of an assignment and,
					// if that's the case, add it in a corresponding assignment statement
					if t, ok := body.(expAssignTarget); ok {
						return t
					}
					panic(NewMacroException("The body of this macro is not a suitable left-hand side for an assignment statement", call.Pos()))
				}
				return target
			})
			expandedLhs := NewPAssign(PDelimited_Update(assign.Targets(), expandedTargets), assign.Op(), assign.Rhs(), assign.Pos())
			return rt.T2[PNode, ContextA[PNode]](ExpandMacroIfValid(expandedLhs, ctx), ctx), true
		}
		// Handles all other calls to macros
		return rt.T2[PNode, ContextA[PNode]](ExpandMacroIfValid(node, ctx), ctx), true
	}, Traverse.TopDown()).Repeat()

	return rt.TryCatch(func() T {
		return rt.As[T](expander.Execute(root))
	}, func(err error) (T, bool) {
		if problem, ok := err.(*ParseTreeDuplicationError); ok {
			panic(NewMacroException("Macro expansion would result in invalid code (encountered ParseTreeDuplicationError:)\n"+problem.GetMessage(), problem.Original().Pos()))
		}
		var zero T
		return zero, false
	}, nil)
}

// MakeReplacer builds the strategy that replaces macro parameters by their respective arguments.
// The second returned value collects unreplaced variables (free variables). When the strategy is
// executed with the default context no variables are replaced and only free variables are collected.
func (me *MacroExpanderT) MakeReplacer() (Strategy[PNode, *ContextC[PNode, *ReplaceContext]], *rt.MutSet[string]) {
	freeVars := rt.NewMutSet[string]()
	// Strategy to replace macro's parameters by their respective arguments
	replacer := StrategyBuilder.Context(func(p rt.Tuple2[PNode, *ContextC[PNode, *ReplaceContext]]) (rt.Tuple2[PNode, *ContextC[PNode, *ReplaceContext]], bool) {
		n, ctx := p.F1, p.F2
		c := ctx.C()
		if b, ok := n.(PBinder); ok {
			// Variable binding: add bound variables to the context so that they don't get replaced
			var names []string
			for _, v := range b.BoundVars() {
				names = append(names, v.Idndef().Name())
			}
			return rt.T2[PNode, *ContextC[PNode, *ReplaceContext]](b, ctx.UpdateContext(NewReplaceContext(c.ParamToArgMap(), c.BoundVars().PlusAll(names)))), true
		}
		// Variable use: macro parameters are replaced by their respective argument expressions
		if varUse, ok := n.(*PIdnUseExp); ok && !c.BoundVars().Contains(varUse.Name()) {
			if arg, found := c.ParamToArgMap().Lookup(varUse.Name()); found {
				return rt.T2[PNode, *ContextC[PNode, *ReplaceContext]](PNode_DeepCopyAll[PNode](arg),
					ctx.UpdateContext(NewReplaceContext(rt.EmptyMap[string, PExp](), c.BoundVars()))), true
			}
			freeVars.Add(varUse.Name())
			return rt.T2[PNode, *ContextC[PNode, *ReplaceContext]](varUse, ctx), true
		}
		if varUse, ok := n.(*PIdnRef); ok && !c.BoundVars().Contains(varUse.Name()) {
			if arg, found := c.ParamToArgMap().Lookup(varUse.Name()); found {
				replacement := PNode_DeepCopyAll[PNode](arg)
				r := varUse.Replace(replacement)
				if !r.IsDefined() {
					panic(NewMacroException(fmt.Sprintf("macro expansion cannot substitute expression `%s` at %s in non-expression position at %s.",
						replacement.Pretty(rt.EmptyPF[PNode, string]()), rt.Str(replacement.Pos().F1), rt.Str(varUse.Pos().F1)), replacement.Pos()))
				}
				return rt.T2[PNode, *ContextC[PNode, *ReplaceContext]](r.Get(),
					ctx.UpdateContext(NewReplaceContext(rt.EmptyMap[string, PExp](), c.BoundVars()))), true
			}
			freeVars.Add(varUse.Name())
			return rt.T2[PNode, *ContextC[PNode, *ReplaceContext]](varUse, ctx), true
		}
		if label, ok := n.(*PLabel); ok && !c.BoundVars().Contains(label.Idndef().Name()) {
			lName := label.Idndef()
			if arg, found := c.ParamToArgMap().Lookup(lName.Name()); found {
				replacement := PNode_DeepCopyAll[PNode](arg)
				var replaced *PIdnDef
				if r, ok := replacement.(*PIdnUseExp); ok {
					replaced = NewPIdnDef(r.Name(), r.Pos())
				} else {
					panic(NewMacroException(fmt.Sprintf("macro expansion cannot substitute expression `%s` at %s in non-expression position at %s.",
						replacement.Pretty(rt.EmptyPF[PNode, string]()), rt.Str(replacement.Pos().F1), rt.Str(lName.Pos().F1)), replacement.Pos()))
				}
				return rt.T2[PNode, *ContextC[PNode, *ReplaceContext]](NewPLabel(label.Label(), replaced, label.Invs(), label.Pos()),
					ctx.UpdateContext(NewReplaceContext(rt.EmptyMap[string, PExp](), c.BoundVars()))), true
			}
			freeVars.Add(lName.Name())
			return rt.T2[PNode, *ContextC[PNode, *ReplaceContext]](label, ctx), true
		}
		var zero rt.Tuple2[PNode, *ContextC[PNode, *ReplaceContext]]
		return zero, false
	}, NewReplaceContext(rt.EmptyMap[string, PExp](), rt.EmptySet[string]()), Traverse.TopDown())
	return replacer, freeVars
}

// expanderHandlesWithoutMacro reports whether `expander` in DoExpandDefines reports an error for `n`
// even if `n` uses no macro. Keep this in sync with `expander`.
func macroExpander_expanderHandlesWithoutMacro(n PNode) bool {
	switch x := n.(type) {
	case *PMacroType:
		return true
	case *PAssign:
		for _, t := range x.Targets().ToSeq() {
			if _, ok := t.(*PCall); ok {
				return true
			}
		}
		return false
	default:
		return false
	}
}

// mayInvolveMacros reports whether `p` defines a macro or contains a node for which
// expanderHandlesWithoutMacro holds.
func (me *MacroExpanderT) mayInvolveMacros(p *PProgram) bool {
	var root PNode = p
	return Visitor.ExistsDefined[PNode, struct{}](root, PNodeObj.CallSubnodes, func(n PNode) (struct{}, bool) {
		if _, isDefine := n.(*PDefine); isDefine || macroExpander_expanderHandlesWithoutMacro(n) {
			return struct{}{}, true
		}
		return struct{}{}, false
	})
}

// macroExpander_parameterNames gives the parameter names of a macro definition (empty when it has none).
func macroExpander_parameterNames(define *PDefine) []string {
	if !define.Parameters().IsDefined() {
		return nil
	}
	return rt.Map1(define.Parameters().Get().Inner().ToSeq(), func(p *PDefineParam) string { return p.Idndef().Name() })
}

// macroExpander_paramsSeq is `macroDefinition.parameters.map(_.inner.toSeq)`.
func macroExpander_paramsSeq(define *PDefine) rt.Option[[]*PDefineParam] {
	if !define.Parameters().IsDefined() {
		return rt.None[[]*PDefineParam]()
	}
	return rt.Some(define.Parameters().Get().Inner().ToSeq())
}

// macroOptLen is `_.length` lifted over an Option.
func macroOptLen[T any](o rt.Option[[]T]) rt.Option[int] {
	if !o.IsDefined() {
		return rt.None[int]()
	}
	return rt.Some(len(o.Get()))
}

// macroExpander_mapParamsToArgs is `params.getOrElse(Nil).map(_.idndef.name).zip(args.getOrElse(Nil)).toMap`.
func macroExpander_mapParamsToArgs(params rt.Option[[]*PDefineParam], args rt.Option[[]PExp]) rt.Map[string, PExp] {
	var names []string
	if params.IsDefined() {
		for _, p := range params.Get() {
			names = append(names, p.Idndef().Name())
		}
	}
	var argSeq []PExp
	if args.IsDefined() {
		argSeq = args.Get()
	}
	var pairs []rt.Tuple2[string, PExp]
	for i := 0; i < len(names) && i < len(argSeq); i++ {
		pairs = append(pairs, rt.T2(names[i], argSeq[i]))
	}
	return rt.MapOf(pairs...)
}

// macroExpander_isLocationAccess is `body.isInstanceOf[PLocationAccess]`.
func macroExpander_isLocationAccess(body PNode) bool {
	_, ok := body.(PLocationAccess)
	return ok
}

// macroExpander_sameKindPair is the non-error cases of the (call, body) match in ExpandMacroIfValid:
// (PStmt, PStmt) | (PExp, PExp) | (PType, PType) | (PIdnUseExp, PIdnUse).
func macroExpander_sameKindPair(call PNode, body PNode) bool {
	_, callStmt := call.(PStmt)
	_, bodyStmt := body.(PStmt)
	_, callExp := call.(PExp)
	_, bodyExp := body.(PExp)
	_, callType := call.(PType)
	_, bodyType := body.(PType)
	_, callIdnUseExp := call.(*PIdnUseExp)
	_, bodyIdnUse := body.(PIdnUse)
	return (callStmt && bodyStmt) || (callExp && bodyExp) || (callType && bodyType) || (callIdnUseExp && bodyIdnUse)
}

// macroPos converts a PDefine position (FilePosition pair) to the (Position, Position) pair used by errors.
func macroPos(p rt.Tuple2[Position, Position]) rt.Tuple2[Position, Position] { return p }

// Selected original MacroExpander reports buffer (no expansion branch).
type sourceMacroReportBuffer struct{values []ParseReport}
