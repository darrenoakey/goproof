// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/GhostMiscTyping.scala.
//
// Placement: Scala `trait GhostMiscTyping extends BaseTyping { this: TypeInfoImpl => }` is a mixin on
// TypeInfoImpl, so it is translated as methods on *TypeInfoImpl in package implementation
// (same placement as ghost_id_typing.go; integration owner ruling, board 110455).
//
// Translation notes (behaviour preserved):
//   - Scala `error(n, msg, cond)` is sourcebase.ErrorMessage; `message(n, msg, cond = c)` likewise.
//   - Scala `violation(msg)` / `Violation.violation(msg)` is util.Violation, which panics.
//   - Scala `Option` results use Go pointers or (value, bool) pairs as in the other ghost files.
//   - The overloads of Scala `typ` are exprType, MiscType and TypOfBuiltInMemberTag; on an entity's
//     context they are the TypOf* methods of info.ExternalTypeInfo.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	"gobra-direct/frontend/info"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// wellDefGhostMisc returns the well-definedness messages of a ghost miscellaneous node.
// Scala: private[typing] def wellDefGhostMisc(misc: PGhostMisc).
func (t *TypeInfoImpl) wellDefGhostMisc(misc ast.PGhostMisc) []sourcebase.Message {
	switch m := misc.(type) {
	case *ast.PClosureSpecInstance:
		return t.wellDefClosureSpecInstanceResolved(m)
	case *ast.PBoundVariable:
		return sourcebase.NoMessages()
	case *ast.PTrigger:
		var out []sourcebase.Message
		for _, e := range m.Exps.Values() {
			out = append(out, t.isWeaklyPureExpr(e)...)
		}
		return out
	case *ast.PExplicitGhostParameter:
		return sourcebase.NoMessages()
	case ast.PPredConstructorBase:
		return t.wellDefPredConstructorBase(m)
	case *ast.PDomainAxiom:
		return exprMessages(t.AssignableTo().Errors(assignTriple{t.exprType(m.Exp), st.BooleanT, false}, m), t.isPureExpr(m.Exp))
	case *ast.PDomainFunction:
		out := sourcebase.ErrorMessage(m, "Uninterpreted functions must have exactly one return argument", m.Result.Outs.Len() != 1)
		return append(out, t.nonVariadicArguments(m.Args.Values())...)
	case *ast.PAdtClause:
		return sourcebase.NoMessages()
	case ast.PMatchPattern:
		return t.wellDefMatchPattern(m)
	case *ast.PMatchStmtCase, *ast.PMatchExpCase, *ast.PMatchExpDefault:
		return sourcebase.NoMessages()
	case *ast.PImplementationProofPredicateAlias:
		return t.wellDefImplementationProofPredicateAlias(m)
	case *ast.PBackendAnnotation:
		return sourcebase.NoMessages()
	default:
		util.Violation("unmatched ghost misc")
		return nil
	}
}

// wellDefClosureSpecInstanceResolved is the PClosureSpecInstance case of wellDefGhostMisc.
// It dispatches on the resolved identifier as the Scala match does.
func (t *TypeInfoImpl) wellDefClosureSpecInstanceResolved(c *ast.PClosureSpecInstance) []sourcebase.Message {
	// Scala: resolve(id) match { ... case _ => error }; an unresolved id takes the default branch.
	noClosureSpec := func() []sourcebase.Message {
		return sourcebase.ErrorMessage(c.Func,
			fmt.Sprintf("identifier %v does not identify a closure spec declaration or a named function literal", c.Func),
			true)
	}
	// The type of the identifier is only a FunctionT in the branches that use it.
	argTypes := func() []st.Type { return t.exprOrTypeType(c.Func).(*st.FunctionT).Args() }
	pat, resolved := t.Resolve(c.Func)
	if !resolved {
		return noClosureSpec()
	}
	switch r := pat.(type) {
	case *ap.ClosureSpec:
		return t.wellDefClosureSpecInstanceParams(c, zipParamType(r.Symb.Args(), argTypes()))
	case *ap.Closure:
		if c.Params.Len() == 0 || len(t.CapturedLocalVariables(r.Symb.Lit.Decl)) == 0 {
			return t.wellDefClosureSpecInstanceParams(c, zipParamType(r.Symb.Args(), argTypes()))
		}
		return sourcebase.ErrorMessage(c,
			fmt.Sprintf("function literal %v captures variables, so it cannot be used to derive a parametrized spec instance", r.Symb.Lit.Id.Get()),
			true)
	case *ap.Function:
		return sourcebase.ErrorMessage(c.Func,
			fmt.Sprintf("function %v cannot be used as a closure spec; closure specs have to be declared with 'spec' instead of 'func'", c.Func),
			true)
	default:
		return noClosureSpec()
	}
}

// zipParamType is Scala `args zip fType.args`.
func zipParamType(params []ast.PParameter, types []st.Type) []paramType {
	n := len(params)
	if len(types) < n {
		n = len(types)
	}
	out := make([]paramType, n)
	for i := 0; i < n; i++ {
		out[i] = paramType{Param: params[i], Typ: types[i]}
	}
	return out
}

// paramType pairs a parameter with its type (Scala Vector[(PParameter, Type)]).
type paramType struct {
	Param ast.PParameter
	Typ   st.Type
}

// wellDefPredConstructorBase is the PPredConstructorBase case of wellDefGhostMisc.
func (t *TypeInfoImpl) wellDefPredConstructorBase(p ast.PPredConstructorBase) []sourcebase.Message {
	switch b := p.(type) {
	case *ast.PFPredBase:
		switch t.Entity().Apply(b.Id).(type) {
		case *st.FPredicate, *st.BuiltInFPredicate:
			return sourcebase.NoMessages()
		default:
			return sourcebase.ErrorMessage(p, fmt.Sprintf("identifier %v does not identify a predicate", b.Id), true)
		}
	case *ast.PDottedBase:
		invalidBase := func() []sourcebase.Message {
			return sourcebase.ErrorMessage(b.RecvWithId, fmt.Sprintf("invalid base %v for predicate constructor", b), true)
		}
		pat, resolved := t.Resolve(b.RecvWithId)
		if !resolved {
			return invalidBase()
		}
		switch pat.(type) {
		case *ap.Predicate, *ap.ReceivedPredicate, *ap.ImplicitlyReceivedInterfacePredicate:
			return sourcebase.NoMessages()
		case *ap.PredicateExpr:
			return sourcebase.NoMessages()
		default:
			return invalidBase()
		}
	default:
		util.Violation("unmatched predicate constructor base")
		return nil
	}
}

// wellDefMatchPattern is the PMatchPattern case of wellDefGhostMisc.
func (t *TypeInfoImpl) wellDefMatchPattern(m ast.PMatchPattern) []sourcebase.Message {
	switch p := m.(type) {
	case *ast.PMatchAdt:
		switch clauseT := t.SymbType(p.Clause).(type) {
		case *st.AdtClauseT:
			fieldTypes := make([]st.Type, p.Fields.Len())
			for i, f := range p.Fields.Values() {
				fieldTypes[i] = t.MiscType(f)
			}
			clauseFields := clauseT.Fields()
			clauseFieldTypes := make([]st.Type, len(clauseFields))
			for i, f := range clauseFields {
				clauseFieldTypes[i] = f.Type
			}
			mayInit := t.IsEnclosingMayInit(m)
			out := sourcebase.ErrorMessage(m,
				fmt.Sprintf("Expected %d patterns, but got %d", len(clauseFieldTypes), len(fieldTypes)),
				len(clauseFieldTypes) != len(fieldTypes))
			n := len(fieldTypes)
			if len(clauseFieldTypes) < n {
				n = len(clauseFieldTypes)
			}
			for i := 0; i < n; i++ {
				out = append(out, t.AssignableTo().Errors(assignTriple{fieldTypes[i], clauseFieldTypes[i], mayInit}, m)...)
			}
			return out
		default:
			util.Violation("Pattern matching only works on ADT Literals")
			return nil
		}
	case *ast.PMatchValue:
		return t.isPureExpr(p.Lit)
	default:
		return sourcebase.NoMessages()
	}
}

// wellDefImplementationProofPredicateAlias is the PImplementationProofPredicateAlias case of wellDefGhostMisc.
func (t *TypeInfoImpl) wellDefImplementationProofPredicateAlias(n *ast.PImplementationProofPredicateAlias) []sourcebase.Message {
	// Scala: case tree.parent(ip: PImplementationProof), which matches a single parent only.
	parents := t.tree.Parent().Apply(n)
	if len(parents) != 1 {
		util.Violation("Encountered ill-formed program AST")
		return nil
	}
	ip, ok := parents[0].(*ast.PImplementationProof)
	if !ok {
		util.Violation("Encountered ill-formed program AST")
		return nil
	}
	itfPred, isSpec := t.Entity().Apply(n.Left).(*st.MPredicateSpec)
	if !isSpec {
		return sourcebase.ErrorMessage(n.Left, "Left-hand side must be a predicate of the super type interface", true)
	}
	noPredicate := func() []sourcebase.Message {
		return sourcebase.ErrorMessage(n.Right, "Right-hand side must be a predicate (without a receiver)", true)
	}
	pat, resolved := t.Resolve(n.Right)
	if !resolved {
		return noPredicate()
	}
	implPred, isPred := pat.(*ap.Predicate)
	if !isPred {
		return noPredicate()
	}
	expected := st.NewPredT(append([]st.Type{t.SymbType(ip.SubT)}, typesOfParams(itfPred.Args(), itfPred.Context())...))
	actual := st.NewPredT(typesOfParams(implPred.Symb.Args(), implPred.Symb.Context()))
	return sourcebase.MessageOf(n.Right,
		fmt.Sprintf("Right-hand side must have signature %v, but has signature %v", expected, actual),
		sourcebase.Error, !t.IdenticalTypes().Apply(typePair{expected, actual}))
}

// typesOfParams is Scala `args map context.typ`. The entity's context is the owning package's type info.
func typesOfParams(args []ast.PParameter, context st.ExternalTypeInfo) []st.Type {
	ctx := context.(info.ExternalTypeInfo)
	out := make([]st.Type, len(args))
	for i, arg := range args {
		out[i] = ctx.TypOfMisc(arg)
	}
	return out
}

// ghostMiscType returns the type of a ghost miscellaneous node.
// Scala: private[typing] def ghostMiscType(misc: PGhostMisc): Type.
func (t *TypeInfoImpl) ghostMiscType(misc ast.PGhostMisc) st.Type {
	switch m := misc.(type) {
	case *ast.PClosureSpecInstance:
		fType := t.exprOrTypeType(m.Func).(*st.FunctionT)
		if m.ParamKeys().Len() == 0 {
			fArgs := fType.Args()
			return st.NewFunctionT(fArgs[minInt(m.Params.Len(), len(fArgs)):], fType.Result())
		}
		pat, resolved := t.Resolve(m.Func)
		if !resolved {
			util.Violation(fmt.Sprintf("expected a closure spec or closure, but got %v", m.Func))
			return nil
		}
		target, isTarget := pat.(ap.ClosureSpecTarget)
		if !isTarget {
			util.Violation(fmt.Sprintf("expected a closure spec or closure, but got %v", m.Func))
			return nil
		}
		f := target.GetSymb().(st.ClosureSpecTarget)
		paramSet := map[string]bool{}
		for _, k := range m.ParamKeys().Values() {
			paramSet[k] = true
		}
		var args []st.Type
		for _, pair := range zipParamType(f.Args(), fType.Args()) {
			switch p := pair.Param.(type) {
			case *ast.PNamedParameter:
				if paramSet[p.Id.Name] {
					continue
				}
			case *ast.PExplicitGhostParameter:
				if np, isNamed := p.Actual.(*ast.PNamedParameter); isNamed && paramSet[np.Id.Name] {
					continue
				}
			}
			args = append(args, pair.Typ)
		}
		return st.NewFunctionT(args, fType.Result())
	case *ast.PBoundVariable:
		return t.typeSymbType(m.Typ)
	case *ast.PTrigger:
		return st.BooleanT
	case *ast.PExplicitGhostParameter:
		return t.miscType(m.Actual)
	case ast.PPredConstructorBase:
		switch b := m.(type) {
		case *ast.PDottedBase:
			return t.exprOrTypeType(b.RecvWithId)
		case *ast.PFPredBase:
			return t.IdType(b.Id)
		default:
			util.Violation("unmatched predicate constructor base")
			return nil
		}
	case *ast.PDomainAxiom, *ast.PDomainFunction:
		return st.UnknownType
	case *ast.PAdtClause:
		return st.UnknownType
	case ast.PMatchPattern:
		return t.ghostMatchPatternType(m)
	case *ast.PMatchStmtCase, *ast.PMatchExpCase, *ast.PMatchExpDefault:
		return st.UnknownType
	case *ast.PImplementationProofPredicateAlias:
		return st.UnknownType
	case *ast.PBackendAnnotation:
		return st.UnknownType
	default:
		util.Violation("unmatched ghost misc")
		return nil
	}
}

// ghostMatchPatternType is the PMatchPattern case of ghostMiscType.
func (t *TypeInfoImpl) ghostMatchPatternType(m ast.PMatchPattern) st.Type {
	switch p := m.(type) {
	case *ast.PMatchBindVar:
		return t.IdType(p.Idn)
	case *ast.PMatchAdt:
		switch c := t.SymbType(p.Clause).(type) {
		case *st.AdtClauseT:
			return c.DeclaredType()
		default:
			return c
		}
	case *ast.PMatchValue:
		return t.exprType(p.Lit)
	case *ast.PMatchWildcard:
		return t.wildcardMatchType(p)
	default:
		util.Violation("unmatched match pattern")
		return nil
	}
}

// wildcardMatchType returns the type matched by the wildcard w.
// Scala: private def wildcardMatchType(w: PMatchWildcard): Type.
func (t *TypeInfoImpl) wildcardMatchType(w *ast.PMatchWildcard) st.Type {
	parent := t.tree.Parent().Apply(w)
	if len(parent) != 1 {
		util.Violation("Did not find root for wildcard in wildcardMatchType")
		return nil
	}
	switch p := parent[0].(type) {
	case *ast.PMatchAdt:
		index := -1
		for i, f := range p.Fields.Values() {
			if f == ast.PMatchPattern(w) {
				index = i
				break
			}
		}
		adtClauseT := rt.As[*st.AdtClauseT](t.UnderlyingType().Apply(t.typeSymbType(p.Clause)))
		if index < len(adtClauseT.Fields()) {
			return adtClauseT.TypeAt(index)
		}
		return st.UnknownType // Error is found when PMatchADT is checked higher up the ADT
	case *ast.PMatchExpCase:
		if root := t.tree.Parent().Apply(p); len(root) == 1 {
			if m, ok := root[0].(*ast.PMatchExp); ok {
				return t.exprType(m.Exp)
			}
		}
		util.Violation("Found wildcard with unexpected root in wildcardMatchType")
		return nil
	case *ast.PMatchStmtCase:
		if root := t.tree.Parent().Apply(p); len(root) == 1 {
			if m, ok := root[0].(*ast.PMatchStatement); ok {
				return t.exprType(m.Exp)
			}
		}
		util.Violation("Found wildcard with unexpected root in wildcardMatchType")
		return nil
	default:
		util.Violation("Found wildcard with unexpected root in wildcardMatchType")
		return nil
	}
}

// minInt returns the smaller of a and b (Scala fType.args.drop(params.size) saturates at the end).
func minInt(a, b int) int {
	if a < b {
		return a
	}
	return b
}

// wellDefClosureSpecInstanceParams checks a closure spec instance against the function's argument types.
// Scala: private def wellDefClosureSpecInstanceParams(c, fArgs).
func (t *TypeInfoImpl) wellDefClosureSpecInstanceParams(c *ast.PClosureSpecInstance, fArgs []paramType) []sourcebase.Message {
	switch {
	case c.Params.Len() > len(fArgs):
		return sourcebase.ErrorMessage(c, fmt.Sprintf("spec instance %v has too many parameters (more than the arguments of function %v)", c, c.Func), true)
	case c.ParamKeys().Len() == 0:
		// we disallow calling closures from initialization code. Thus, it is safe to use the more permissive notion
		// of assignability here (where mayInit = false).
		var out []sourcebase.Message
		exprs := c.ParamExprs().Values()
		for i, exp := range exprs[:min(len(exprs), len(fArgs))] {
			out = append(out, t.AssignableTo().Errors(assignTriple{t.exprType(exp), fArgs[i].Typ, false}, exp)...)
		}
		return out
	case c.ParamKeys().Len() == c.Params.Len():
		argsTypeMap := map[string]st.Type{}
		for _, a := range fArgs {
			switch p := a.Param.(type) {
			case *ast.PNamedParameter:
				argsTypeMap[p.Id.Name] = a.Typ
			case *ast.PExplicitGhostParameter:
				if np, ok := p.Actual.(*ast.PNamedParameter); ok {
					argsTypeMap[np.Id.Name] = a.Typ
				}
			}
		}
		var out []sourcebase.Message
		seen := map[string]bool{}
		for _, k := range c.ParamKeys().Values() {
			if seen[k] {
				out = append(out, sourcebase.ErrorMessage(k, fmt.Sprintf("duplicate parameter key %v", k), true)...)
			}
			seen[k] = true
		}
		keys, exprs := c.ParamKeys().Values(), c.ParamExprs().Values()
		// Scala (paramKeys zip paramExprs zip ps) truncates to the shortest input.
		for i := 0; i < min(len(keys), len(exprs), c.Params.Len()); i++ {
			t2, found := argsTypeMap[keys[i]]
			if !found {
				key := c.Params.At(i).Key
				out = append(out, sourcebase.ErrorMessage(key.Get(), fmt.Sprintf("could not find argument %v in the function %v", keys[i], c.Func), true)...)
				continue
			}
			out = append(out, t.AssignableTo().Errors(assignTriple{t.exprType(exprs[i]), t2, false}, exprs[i])...)
		}
		for _, exp := range c.ParamExprs().Values() {
			out = append(out, t.isPureExpr(exp)...)
		}
		return out
	default:
		return sourcebase.ErrorMessage(c, "mixture of 'field:expression' and 'expression' elements in closure spec instance", true)
	}
}

// assignableToSpec checks that e is an expression assignable to the assertion type.
// Scala: def assignableToSpec(e: PExpression): Messages.
func (t *TypeInfoImpl) assignableToSpec(e ast.PExpression) []sourcebase.Message {
	mayInit := t.IsEnclosingMayInit(e)
	return exprMessages(
		t.isExprOut(e),
		t.AssignableTo().Errors(assignTriple{t.exprType(e), st.AssertionT, mayInit}, e),
		t.isWeaklyPureExpr(e),
	)
}

// illegalPreconditionNode reports nodes that are not permitted in a precondition.
// Scala: private def illegalPreconditionNode(n: PNode, ownOutParams: Vector[PNamedParameter]).
func (t *TypeInfoImpl) illegalPreconditionNode(n ast.PNode, ownOutParams []*ast.PNamedParameter) []sourcebase.Message {
	switch x := n.(type) {
	case *ast.POld, *ast.PLabeledOld, *ast.PBefore:
		return t.illegalOldNode(n, "preconditions")
	case *ast.PIdnUse:
		if op, isOut := t.Entity().Apply(x).(*st.OutParameter); isOut {
			for _, p := range ownOutParams {
				if p == op.Decl {
					return sourcebase.MessageOf(x, fmt.Sprintf("output parameter '%v' cannot be referenced in a precondition", x.Name), sourcebase.Error, true)
				}
			}
		}
		return sourcebase.NoMessages()
	default:
		return sourcebase.NoMessages()
	}
}

// illegalOldNode reports old, labeled old, and before expressions, which are not permitted in context.
// The lhs label is exempt, as it refers to the state of the left-hand side of an enclosing magic wand.
// Scala: private[typing] def illegalOldNode(n: PNode, context: String).
func (t *TypeInfoImpl) illegalOldNode(n ast.PNode, context string) []sourcebase.Message {
	switch x := n.(type) {
	case *ast.PLabeledOld:
		if x.Label.Name == ast.PLabelNodeLhsLabel {
			return sourcebase.NoMessages()
		}
		return sourcebase.MessageOf(n, fmt.Sprintf("old expressions are not permitted in %s", context), sourcebase.Error, true)
	case *ast.POld, *ast.PBefore:
		return sourcebase.MessageOf(n, fmt.Sprintf("old expressions are not permitted in %s", context), sourcebase.Error, true)
	default:
		return sourcebase.NoMessages()
	}
}

// ghostMemberType returns the type of a ghost type member.
// Scala: private[typing] def ghostMemberType(typeMember: GhostTypeMember): Type.
func (t *TypeInfoImpl) ghostMemberType(typeMember st.GhostTypeMember) st.Type {
	switch m := typeMember.(type) {
	case *st.MPredicateImpl:
		return st.NewFunctionT(typesOfParams(m.Decl.Args.Values(), m.Context()), st.AssertionT)
	case *st.MPredicateSpec:
		return st.NewFunctionT(typesOfParams(m.Decl.Args.Values(), m.Context()), st.AssertionT)
	case st.GhostStructMember:
		panic("scala.NotImplementedError: an implementation is missing") // Scala: case _: GhostStructMember => ???
	case *st.AdtDestructor:
		return m.Context().(info.ExternalTypeInfo).SymbType(m.Decl.Typ)
	case *st.AdtDiscriminator:
		return st.BooleanT
	case *st.AdtClause:
		return m.Context().(info.ExternalTypeInfo).DeclaredSymbType(m.TypeDecl)
	case *st.BuiltInMPredicate:
		return t.TypOfBuiltInMemberTag(m.Tag())
	case *st.DomainFunction:
		return st.NewFunctionT(typesOfParams(m.Args(), m.Context()), m.Context().(info.ExternalTypeInfo).TypOfMisc(m.Result()))
	default:
		util.Violation("unmatched ghost type member")
		return nil
	}
}

// wellDefSpec is the well-definedness check of a specification (Scala implicit lazy val wellDefSpec).
// It is the PFunctionSpec and PLoopSpec case analysis of GhostMiscTyping.scala.
func (t *TypeInfoImpl) wellDefSpec(spec ast.PSpecification) []sourcebase.Message {
	switch n := spec.(type) {
	case *ast.PFunctionSpec:
		// Collect the named output parameters of the spec's owner so that we only reject references to those
		// (and not to outputs of an enclosing function, method, or closure).
		var ownOutParams []*ast.PNamedParameter
		if p, ok := t.tree.Parent().Apply(n)[0].(ast.PCodeRootWithResult); ok {
			for _, o := range p.GetResult().Outs.Values() {
				switch x := o.(type) {
				case *ast.PNamedParameter:
					ownOutParams = append(ownOutParams, x)
				case *ast.PExplicitGhostParameter:
					if np, ok := x.Actual.(*ast.PNamedParameter); ok {
						ownOutParams = append(ownOutParams, np)
					}
				}
			}
		}
		var out []sourcebase.Message
		for _, c := range n.Clauses.Values() {
			out = append(out, t.assignableToSpec(c.GetExp())...)
		}
		for _, pre := range n.Pres() {
			for _, node := range append([]ast.PNode{pre}, t.allChildren(pre)...) {
				out = append(out, t.illegalPreconditionNode(node, ownOutParams)...)
			}
		}
		for _, m := range n.TerminationMeasures.Values() {
			out = append(out, t.wellDefTerminationMeasure(m)...)
		}
		// termination measures of members are encoded as preconditions, so they cannot refer to the pre-state
		for _, m := range n.TerminationMeasures.Values() {
			for _, node := range t.allChildren(m) {
				out = append(out, t.illegalOldNode(node, "termination measures")...)
			}
		}
		// if has conditional clause, all clauses must be conditional; can only have one non-conditional clause
		out = append(out, sourcebase.ErrorMessage(n,
			"Specifications can either contain one non-conditional termination measure or multiple conditional-termination measures.",
			n.TerminationMeasures.Len() > 1 && !t.allConditional(n.TerminationMeasures.Values()))...)
		// measures must have the same type
		out = append(out, sourcebase.ErrorMessage(n, "Termination measures must all have the same type.", !t.hasSameMeasureType(n.TerminationMeasures.Values()))...)
		out = append(out, sourcebase.ErrorMessage(n, "Opaque can only be used in combination with pure.", n.IsOpaque && !n.IsPure)...)
		out = append(out, sourcebase.ErrorMessage(n, "Annotation 'opensInvariants' can only be used in ghost members.", n.OpensInvs && !t.IsEnclosingGhost().Apply(t.EnclosingCodeRoot().Apply(n)))...)
		return append(out, sourcebase.ErrorMessage(n, "Annotation 'opensInvariants' can only be used in non-pure members.", n.OpensInvs && n.IsPure)...)

	case *ast.PLoopSpec:
		var out []sourcebase.Message
		for _, inv := range n.Invariants.Values() {
			out = append(out, t.assignableToSpec(inv)...)
		}
		if n.TerminationMeasure.IsDefined() {
			out = append(out, t.wellDefTerminationMeasure(n.TerminationMeasure.Get())...)
		}
		return append(out, sourcebase.ErrorMessage(n, "Termination measures of loops cannot be conditional.",
			n.TerminationMeasure.IsDefined() && t.isConditional(n.TerminationMeasure.Get()))...)

	default:
		util.Violation("unmatched specification")
		return nil
	}
}

// allConditional is Scala terminationMeasures.forall(isConditional).
func (t *TypeInfoImpl) allConditional(measures []ast.PTerminationMeasure) bool {
	for _, m := range measures {
		if !t.isConditional(m) {
			return false
		}
	}
	return true
}
