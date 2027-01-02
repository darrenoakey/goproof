// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/Consistency.scala

package silver

import (
	"fmt"
	"reflect"
	"regexp"

	"gobra-direct/viper/rt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourcewritervec"
)

// An utility object for consistency checking.
type ConsistencyT struct {
	messages []*FastMessage
 sourceMessages sourcewriterlist.List[*FastMessage]
	// Set to enable legacy mode where permission amounts in function preconditions have their usual meaning instead
	// of just just being treated as a kind of wildcard.
	respectFunctionPrePermAmounts bool
	reservedNames                 rt.Lazy[rt.Set[string]]
    sourceReservedNames scalachamp.Set[string]
}

var Consistency = &ConsistencyT{sourceMessages:sourcewriterlist.Nil[*FastMessage]()}

func (o *ConsistencyT) Messages() []*FastMessage     { return o.messages }
func (o *ConsistencyT) SetMessages(m []*FastMessage) {
    // An arbitrary native projection does not certify source List identity.
    o.messages = m
    o.sourceMessages=sourcewriterlist.List[*FastMessage]{}
}

func (o *ConsistencyT) RecordIfNot(suspect Positioned, property bool, message string) {
	if !property {
        pos := suspect.Pos()
        if o.sourceMessages.Known(){
            if !sourceProgramListMatches(o.sourceMessages,o.messages){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Consistency.messages owner"})}
            m:=FastMessageObj.Apply3(message,pos)
            // Actual FastMessaging.aMessage: IndexedSeq(message), a fresh
            // immutable Vector1, then original List ++ non-List suffix.
            v,known:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*FastMessage](),[]*FastMessage{m})
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source FastMessaging.aMessage"})}
            o.sourceMessages=sourcewriterlist.AppendVector(o.sourceMessages,v)
            o.messages=o.sourceMessages.Values()
        }else{
            o.messages = rt.Concat(o.messages, FastMessaging.AMessage(FastMessageObj.Apply3(message, pos)))
        }
	}
}

// Use this method to enable consistency checks suitable for the legacy mode where permission amounts in function
// preconditions have their standard meaning, instead of always meaning a kind of wildcard.
// In other words, this should be set iff the command line flag "--respectFunctionPrePermAmounts" is set.
func (o *ConsistencyT) SetFunctionPreconditionLegacyMode(enableLegacyMode bool) {
	o.respectFunctionPrePermAmounts = enableLegacyMode
}

func (o *ConsistencyT) ResetMessages() {
    o.sourceMessages=sourcewriterlist.Nil[*FastMessage]()
    o.messages=nil
}
func(o *ConsistencyT)sourceMessagesEmpty()(bool,bool){
    if !sourceProgramListMatches(o.sourceMessages,o.messages){return false,false}
    return o.sourceMessages.IsEmpty(),true
}

func (o *ConsistencyT) RecordIf(suspect Positioned, property bool, message string) {
	o.RecordIfNot(suspect, !property, message)
}

// Names that are not allowed for use in programs.
func (o *ConsistencyT) ReservedNames() rt.Set[string] {
	return o.reservedNames.Get(func() rt.Set[string] {
		return FastParserCompanion.BasicKeywords().Map(PKeyword.Keyword)
	})
}

// Returns true iff the string `name` is a valid identifier.
func (*ConsistencyT) IdentFirstLetter() string { return "[a-zA-Z$_]" }

// Special characters other than dollar ($) and underscore (_) are reserved
// for Viper-internal use.
func (*ConsistencyT) IdentOtherLetterChars() string { return "a-zA-Z0-9$_'@" }

func (o *ConsistencyT) IdentOtherLetter() string { return "[" + o.IdentOtherLetterChars() + "]" }

func (o *ConsistencyT) Identifier() string {
	return o.IdentFirstLetter() + o.IdentOtherLetter() + "*"
}

// consistencyIdentifierPattern is ("^" + identifier + "$").r. Java's $ also matches before a final line terminator.
var consistencyIdentifierPattern = regexp.MustCompile("^[a-zA-Z$_][a-zA-Z0-9$_'@]*(?:\\r\\n|[\\n\\r\\x{85}\\x{2028}\\x{2029}])?$")

func (*ConsistencyT) ValidIdentifier(name string) bool {
	return consistencyIdentifierPattern.MatchString(name)
}

// Returns true iff the string `name` is a valid identifier, and not a reserved word.
func (o *ConsistencyT) ValidUserDefinedIdentifier(name string) bool {
	return o.ValidIdentifier(name) && !o.ReservedNames().Contains(name)
}

// Returns true iff the two arguments are of equal length.
func (*ConsistencyT) SameLength[S, T any](a []T, b []S) bool { return len(a) == len(b) }

// Returns true iff the first argument can be assigned to the second one,
// i.e. if the type of the first one is a subtype of the type of the second one.
func (*ConsistencyT) IsAssignable(a Typed, b Typed) bool { return a.IsSubtype2(b) }

// Returns true iff the arguments are equal of length and
// the elements of the first argument are assignable to the corresponding elements of the second argument
func (o *ConsistencyT) AreAssignable(a []Typed, b []Typed) bool {
	return o.SameLength(a, b) && rt.Forall(rt.Zip(a, b), func(t rt.Tuple2[Typed, Typed]) bool { return o.IsAssignable(t.F1, t.F2) })
}

// Returns true iff there are no duplicates.
func (*ConsistencyT) NoDuplicates[T any](a []T) bool { return len(rt.Distinct(a)) == len(a) }

// consistencyNone is !n.existsDefined { case x if p(x) => }.
func consistencyNone(n Node, p func(Node) bool) bool {
	return !Node_ExistsDefined(n, func(x Node) (struct{}, bool) { return struct{}{}, p(x) })
}

// Returns true if the given node contains no old expression.
func (*ConsistencyT) NoOld(n Node) bool {
	return consistencyNone(n, func(x Node) bool { _, ok := x.(*Old); return ok })
}

// Returns true if the given node contains no labelled-old expression.
func (*ConsistencyT) NoLabelledOld(n Node) bool {
	return consistencyNone(n, func(x Node) bool {
		lo, ok := x.(*LabelledOld)
		return ok && lo.OldLabel() != LabelledOldObj.LhsOldLabel()
	})
}

// Returns true if the given node contains no result.
func (*ConsistencyT) NoResult(n Node) bool {
	return consistencyNone(n, func(x Node) bool { _, ok := x.(*Result); return ok })
}

// Returns true if the given node contains no perm expression.
func (*ConsistencyT) NoPerm(n Node) bool {
	return consistencyNone(n, func(x Node) bool { _, ok := x.(*CurrentPerm); return ok })
}

// Returns true if the given node contains no forperm expression.
func (*ConsistencyT) NoForPerm(n Node) bool {
	return consistencyNone(n, func(x Node) bool { _, ok := x.(*ForPerm); return ok })
}

// Returns true if the given node contains no location accesses.
func (*ConsistencyT) NoLocationAccesses(n Node) bool {
	return consistencyNone(n, func(x Node) bool { _, ok := x.(LocationAccess); return ok })
}

// Returns true if the given node contains no asserting expressions.
func (*ConsistencyT) NoAsserting(n Node) bool {
	return consistencyNone(n, func(x Node) bool { _, ok := x.(*Asserting); return ok })
}

// Returns true if the given node contains no accessibility predicates (unfolding predicates is
// allowed) and no magic wands (applying wands is allowed).
func (*ConsistencyT) NoPermissions(n Node) bool {
	// TODO: The rewriter framework currently doesn't support visitors or collectors,
	//       i.e. strategies that executed for their side-effects or results, but that don't
	//       modify the visited AST.
	found := false
	findPermissions := ViperStrategyObj.Ancestor(func(x rt.Tuple2[Node, ContextA[Node]]) (rt.Tuple2[Node, ContextA[Node]], bool) {
		c := x.F2
		switch x.F1.(type) {
		case *FieldAccessPredicate:
			found = true
			return x, true
		case *PredicateAccessPredicate:
			if c.ParentOption().Forall(func(p Node) bool { _, ok := p.(*Unfolding); return !ok }) {
				found = true
				return x, true
			}
		case *MagicWand:
			if c.ParentOption().Forall(func(p Node) bool { _, ok := p.(*Applying); return !ok }) {
				found = true
				return x, true
			}
		}
		return x, false
	}, Traverse.TopDown()).Traverse(Traverse.Innermost())

	findPermissions.Execute(n)
	// An extremely narrow temporary fix by G Rahul Kranti Kiran for using the termination check plugin
	if _, ok := n.(ExtensionExp); ok {
		return true
	}
	return !found
}

func (*ConsistencyT) CheckBackendTypes(p *Program, backendName string) []*ConsistencyError {
	var result []*ConsistencyError
	for _, domain := range p.Domains() {
		if domain.Interpretations().IsDefined() {
			if !domain.Interpretations().Get().Contains(backendName) {
				result = rt.Prepend(NewConsistencyError(fmt.Sprintf("Domain %s has no interpretation for backend %s.", domain.Name(), backendName), domain.Pos()), result)
			}
		}
	}
	return result
}

// Convenience methods to treat null values as some other default values (e.g treat null as empty List)
func (*ConsistencyT) NullValue[T any](a T, b T) T {
	v := reflect.ValueOf(any(a))
	if !v.IsValid() || v.Kind() == reflect.Pointer && v.IsNil() {
		return b
	}
	return a
}

// Checks that this boolean expression is pure i.e. it contains no magic wands, access predicates or ghost operations.
func (*ConsistencyT) CheckPure(e Exp) []*ConsistencyError {
	if !e.IsPure() {
		return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("%s is non pure and appears where only pure expressions are allowed.", rt.Str(e)), e.Pos())}
	}
	return nil
}

// Checks that no perm or forperm expression occurs in a node, except inside inhale/exhale statements
func (*ConsistencyT) CheckNoPermForpermExceptInhaleExhale(e Exp) []*ConsistencyError {
	permsAndForperms := Node_DeepCollect(e, func(n Node) (Node, bool) {
		switch n.(type) {
		case *CurrentPerm, *ForPerm:
			return n, true
		}
		return nil, false
	})
	inhalesExhales := Node_DeepCollect(e, func(n Node) (Node, bool) { _, ok := n.(*InhaleExhaleExp); return n, ok })
	return rt.FlatMap(permsAndForperms, func(p Node) []*ConsistencyError {
		if rt.Exists(inhalesExhales, func(ie Node) bool { return ie.Contains(p) }) {
			return nil
		}
		return []*ConsistencyError{NewConsistencyError("Perm and forperm in this context are only allowed if nested under inhale-exhale assertions.", p.(Positioned).Pos())}
	})
}

// Check all properties required for a function body.
func (o *ConsistencyT) CheckFunctionBody(e Exp) []*ConsistencyError {
	return rt.Concat(
		statement_errIf(!o.NoOld(e), "Old expressions are not allowed in functions bodies.", e.Pos()),
		statement_errIf(!o.NoResult(e), "Result expressions are not allowed in functions bodies.", e.Pos()),
		statement_errIf(!o.NoForPerm(e), "Function bodies are not allowed to contain forperm expressions", e.Pos()),
		statement_errIf(!o.NoPerm(e), "Function bodies are not allowed to contain perm expressions", e.Pos()),
		o.CheckPure(e))
}

// Checks that none of the given formal arguments are reassigned inside the body.
func (*ConsistencyT) CheckNoArgsReassigned(args []*LocalVarDecl, b Stmt) []*ConsistencyError {
	argVars := rt.SetOf(rt.Map1(args, func(a *LocalVarDecl) *LocalVar { return a.LocalVar() })...)
	var s []*ConsistencyError

	report := func(n Stmt, l *LocalVar) {
		if argVars.Contains(l) {
			s = rt.Append(s, NewConsistencyError(fmt.Sprintf("%s is a reassignment of formal argument %s.", rt.Str(n), rt.Str(l)), n.Pos()))
		}
	}

	for _, a := range rt.CollectType[*LocalVarAssign](b.Iterator()) {
		report(a, rt.As[*LocalVar](a.Lhs()))
	}
	for _, c := range rt.CollectType[*MethodCall](b.Iterator()) {
		for _, t := range c.Targets() {
			report(c, t)
		}
	}
	for _, n := range rt.CollectType[*NewStmt](b.Iterator()) {
		report(n, n.Lhs())
	}
	return s
}

// Check all properties required for a precondition.
func (o *ConsistencyT) CheckPre(e Exp) []*ConsistencyError {
	var notBoolean []*ConsistencyError
	if !e.IsSubtype(Bool) {
		notBoolean = []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Precondition %s: %s must be boolean.", rt.Str(e), rt.Str(e.Typ())), e.Pos())}
	}
	return rt.Concat(
		notBoolean,
		statement_errIf(!o.NoOld(e), "Old expressions are not allowed in preconditions.", e.Pos()),
		statement_errIf(!o.NoLabelledOld(e), "Labelled-old expressions are not allowed in preconditions.", e.Pos()),
		statement_errIf(!o.NoResult(e), "Result variables are only allowed in postconditions of functions.", e.Pos()))
}

// Check all properties required for a contract expression that is not a postcondition (precondition, invariant, predicate)
func (o *ConsistencyT) CheckNonPostContract(e Exp) []*ConsistencyError {
	var notBoolean []*ConsistencyError
	if !e.IsSubtype(Bool) {
		notBoolean = []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Contract %s: %s must be boolean.", rt.Str(e), rt.Str(e.Typ())), e.Pos())}
	}
	return rt.Concat(
		notBoolean,
		statement_errIf(!o.NoResult(e), "Result variables are only allowed in postconditions of functions.", e.Pos()))
}

// Check all properties required for a postcondition
func (o *ConsistencyT) CheckPost(e Exp) []*ConsistencyError {
	var notBoolean []*ConsistencyError
	if !e.IsSubtype(Bool) {
		notBoolean = []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Postcondition %s: %s must be boolean.", rt.Str(e), rt.Str(e.Typ())), e.Pos())}
	}
	return rt.Concat(
		notBoolean,
		statement_errIf(!o.NoLabelledOld(e), "Labelled-old expressions are not allowed in postconditions.", e.Pos()))
}

func (o *ConsistencyT) CheckWildcardUsage(n Node, inFunction bool) []*ConsistencyError {
	if !o.respectFunctionPrePermAmounts && inFunction {
		return nil
	}

	checkValidUse := func(e Exp) []*ConsistencyError {
		containedWildcards := Node_ShallowCollect(e, func(n Node) (*WildcardPerm, bool) { w, ok := n.(*WildcardPerm); return w, ok })
		if len(containedWildcards) != 0 {
			if _, ok := e.(*WildcardPerm); !ok {
				return []*ConsistencyError{NewConsistencyError("Wildcard occurs inside compound expression (should only occur directly in an accessibility predicate).", e.Pos())}
			}
		}
		return nil
	}

	return rt.FlatMap(n.Iterator(), func(n Node) []*ConsistencyError {
		prm := rt.None[Exp]()
		switch x := n.(type) {
		case *FieldAccessPredicate:
			prm = x.PermExp()
		case *PredicateAccessPredicate:
			prm = x.PermExp()
		}
		if e, ok := prm.Unpack(); ok {
			return checkValidUse(e)
		}
		return nil
	})
}

// checks that all quantified variables appear in all triggers
func (*ConsistencyT) CheckAllVarsMentionedInTriggers(variables []*LocalVarDecl, triggers []*Trigger) []*ConsistencyError {
	var s []*ConsistencyError
	varsInTriggers := rt.Map1(triggers, func(t *Trigger) rt.Set[*LocalVar] { return Expressions.GetContainedVariablesExcludingLet(t) })
	for _, v := range variables {
		for _, varList := range varsInTriggers {
			if !varList.Exists(func(x *LocalVar) bool { return x.Name() == v.Name() }) {
				s = rt.Append(s, NewConsistencyError(fmt.Sprintf("Variable %s is not mentioned in one or more triggers.", v.Name()), v.Pos()))
			}
		}
	}
	for _, t := range triggers {
		for _, e := range t.Exps() {
			if !rt.Exists(variables, func(v *LocalVarDecl) bool { return e.Contains(v.LocalVar()) }) {
				s = rt.Append(s, NewConsistencyError(fmt.Sprintf("Trigger expression %s does not contain any quantified variable.", rt.Str(e)), e.Pos()))
			}
		}
	}
	return s
}

func (*ConsistencyT) NoGhostOperations(n Node) bool {
	return consistencyNone(n, func(x Node) bool {
		switch g := x.(type) {
		case *Unfolding:
			return !g.IsPure()
		case *Applying:
			return !g.IsPure()
		}
		return false
	})
}

// Returns true iff the given expression is a valid trigger.
func (o *ConsistencyT) ValidTrigger(e Exp, program *Program) bool {
	noneForbidden := func(e Exp) bool { return !rt.Exists(e.Iterator(), Expressions.IsForbiddenInTrigger) }
	switch x := e.(type) {
	case *Old: // case corresponds to OldTrigger node
		return o.ValidTrigger(x.Exp(), program)
	case *LabelledOld:
		return o.ValidTrigger(x.Exp(), program)
	case ExtensionExp:
		return x.ExtensionIsValidTrigger()
	case *MagicWand:
		return rt.Forall(x.SubexpressionsToEvaluate(program), noneForbidden)
	case PossibleTrigger, *FieldAccess, *PredicateAccess:
		return noneForbidden(e)
	}
	return false
}

// check if predicate being accessed has just one parameter of type Ref
func (*ConsistencyT) OneRefParam(p *PredicateAccess) bool {
	return len(p.Args2()) == 1 && rt.Equal(p.Args2()[0].Typ(), Ref)
}

func (o *ConsistencyT) OnlyDirectUse(v *LocalVar, e Exp) bool {
	if l, ok := e.(*LocalVar); ok {
		return !rt.Equal(v, l)
	}
	return rt.Forall(e.SubExps(), func(exp Exp) bool { return o.OnlyDirectUse(v, exp) })
}

func (*ConsistencyT) AllVariablesUsed(vars []*LocalVarDecl, resArgs []Exp) bool {
	return rt.Forall(vars, func(v *LocalVarDecl) bool {
		return rt.Exists(resArgs, func(a Exp) bool {
			return rt.Equal(a, v.LocalVar()) ||
				len(Node_DeepCollect(a, func(n Node) (*LocalVar, bool) {
					vr, ok := n.(*LocalVar)
					return vr, ok && rt.Equal(vr, v.LocalVar())
				})) != 0
		})
	})
}

// check all properties that need to be satisfied by the arguments of a forperm expression
func (o *ConsistencyT) CheckForPermArguments(fp *ForPerm, program *Program) {
	var resArgs []Exp
	switch r := fp.Resource().(type) {
	case *FieldAccess:
		resArgs = []Exp{r.Rcv()}
	case *PredicateAccess:
		resArgs = r.Args2()
	case *MagicWand:
		resArgs = r.SubexpressionsToEvaluate(program)
	default:
		panic(rt.NewRuntimeException("Only field access, predicate access and magic wands can be used in 'forperm'" +
			fmt.Sprintf("expressions, but found %s instead", rt.Str(r))))
	}

	o.RecordIfNot(fp, o.AllVariablesUsed(fp.Variables(), resArgs), "All quantified variables need to be used in a resource")

	for _, v := range fp.Variables() {
		for _, arg := range resArgs {
			if _, ok := arg.(*LocalVar); !ok {
				o.RecordIfNot(arg, o.OnlyDirectUse(v.LocalVar(), arg), "Quantified arguments can only be used directly")
			}
		}
	}
}

func (o *ConsistencyT) CheckTriggers(t *Trigger, program *Program) {
	for _, e := range t.Exps() {
		o.RecordIfNot(t, o.ValidTrigger(e, program), fmt.Sprintf("%s is not a valid Trigger", rt.Str(t)))
	}
}

func (*ConsistencyT) CheckNoFunctionRecursesViaPreconditions(program *Program) []*ConsistencyError {
	var s []*ConsistencyError
	Functions.FindFunctionCyclesViaPreconditions(program).Foreach(func(funcName string, cycleSet rt.Set[string]) {
		msg := fmt.Sprintf("Function %s recurses via its precondition", funcName)
		if cycleSet.NonEmpty() {
			msg = fmt.Sprintf("%s: the cycle contains the function(s) %s", msg, rt.MkString(cycleSet.ToSeq(), "", ", ", ""))
		}
		s = rt.Append(s, NewConsistencyError(msg, program.FindFunction(funcName).Pos()))
	})
	return s
}

// Checks consistency that is depends on some context. For example, that some expression
// Foo(...) must be pure except if it occurs inside Bar(...).
//
// @param n The starting node of the consistency check.
// @param p The program.
func (o *ConsistencyT) CheckContextDependentConsistency(n Node, p *Program) []*ConsistencyError {
    if ScopedSourceProgramMarked(p){v,known:=sourceContextDependentConsistency(n,p);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source context consistency"})};return v.Values()}
	c := NewConsistency_Context(p, InsideWandStatusObj.No(), false)
	var s []*ConsistencyError

	Node_VisitWithContext(n, c, func(c *Consistency_Context) rt.PF[Node, *Consistency_Context] {
		return func(n Node) (*Consistency_Context, bool) {
			switch x := n.(type) {
			case *Package:
				locals := rt.Map1(x.ProofScript().ScopedSeqnDeclarations(), func(d Declaration) *LocalVarDecl {
					if localVar, ok := d.(*LocalVarDecl); ok {
						return localVar
					}
					panic(rt.NewMatchError(d))
				})
				s = rt.Concat(s, o.checkMagicWandProofScript(x.ProofScript(), locals))
				return c.withInsideWandStatus(InsideWandStatusObj.Yes()), true

			case *MagicWand:
				s = rt.Concat(s, o.checkWandRelatedOldExpressions(x.Left(), c.withInsideWandStatus(InsideWandStatusObj.Left())))
				s = rt.Concat(s, o.checkWandRelatedOldExpressions(x.Right(), c.withInsideWandStatus(InsideWandStatusObj.Right())))
				s = rt.Concat(s, statement_errIf(!o.NoGhostOperations(x), "Ghost operations may not occur inside of wands.", x.Pos()))
				return c.withInsideWandStatus(InsideWandStatusObj.Yes()), true

			case *LabelledOld:
				if x.OldLabel() == LabelledOldObj.LhsOldLabel() && !c.InsideWandStatus().IsInside() {
					s = rt.Append(s, NewConsistencyError("Labelled old expressions with \"lhs\" label may only occur inside wands and their proof scripts.", x.Pos()))
					return c, true
				}

			case *FieldAccessPredicate, *PredicateAccessPredicate:
				return NewConsistency_Context(c.Program(), c.InsideWandStatus(), true), true

			case *WildcardPerm:
				if !c.InsideAccessPredicateStatus() {
					s = rt.Append(s, NewConsistencyError("\"wildcard\" can only be used in accessibility predicates", x.Pos()))
					return c, true
				}

			case *DomainType:
				domain, ok := c.Program().FindDomainOptionally(x.DomainName()).Unpack()
				if !ok {
					s = rt.Append(s, NewConsistencyError(fmt.Sprintf("DomainType references non-existent domain %s.", x.DomainName()), NoPosition))
				} else if domain.Interpretations().IsDefined() {
					s = rt.Append(s, NewConsistencyError(fmt.Sprintf("DomainType %s references domain with interpretation; must use BackendType instead.", x.DomainName()), NoPosition))
				}
				return c, true

			case *BackendType:
				domain, ok := c.Program().FindDomainOptionally(x.ViperName()).Unpack()
				if !ok {
					s = rt.Append(s, NewConsistencyError(fmt.Sprintf("BackendType references non-existent domain %s.", x.ViperName()), NoPosition))
				} else if domain.Interpretations().IsEmpty() {
					s = rt.Append(s, NewConsistencyError(fmt.Sprintf("BackendType %s references domain without interpretation; must use DomainType instead.", x.ViperName()), NoPosition))
				} else if !rt.Equal(domain.Interpretations().Get(), x.Interpretations()) {
					s = rt.Append(s, NewConsistencyError(fmt.Sprintf("BackendType %s has different interpretations than the domain it references.", x.ViperName()), NoPosition))
				}
				return c, true
			}
			return nil, false
		}
	})

	return s
}

func (*ConsistencyT) checkMagicWandProofScript(script Stmt, locals []*LocalVarDecl) []*ConsistencyError {
	return rt.FlattenOptions(Node_ShallowCollect(script, func(n Node) (rt.Option[*ConsistencyError], bool) {
		switch x := n.(type) {
		case *FieldAssign:
			return rt.Some(NewConsistencyError("Field assignments are not allowed in magic wand proof scripts.", x.Pos())), true
		case *NewStmt:
			return rt.Some(NewConsistencyError("New statements statements are not allowed in magic wand proof scripts.", x.Pos())), true
		case *While:
			return rt.Some(NewConsistencyError("While statements are not allowed in magic wand proof scripts.", x.Pos())), true
		case *LocalVarAssign:
			varName := rt.As[*LocalVar](x.Lhs()).Name()
			if !rt.Exists(locals, func(l *LocalVarDecl) bool { return l.Name() == varName }) {
				return rt.Some(NewConsistencyError("Can only assign to local variables that were declared inside the proof script.", x.Pos())), true
			}
		case *Package:
			return rt.None[*ConsistencyError](), true
		}
		return rt.None[*ConsistencyError](), false
	}))
}

func (o *ConsistencyT) checkWandRelatedOldExpressions(n Node, c *Consistency_Context) []*ConsistencyError {
	var s []*ConsistencyError

	Node_VisitWithContextManually(n, c, func(c *Consistency_Context) rt.PF[Node, struct{}] {
		return func(n Node) (struct{}, bool) {
			switch x := n.(type) {
			case *MagicWand:
				s = rt.Concat(s, o.checkWandRelatedOldExpressions(x.Left(), c.withInsideWandStatus(InsideWandStatusObj.Left())))
				s = rt.Concat(s, o.checkWandRelatedOldExpressions(x.Right(), c.withInsideWandStatus(InsideWandStatusObj.Right())))
				return struct{}{}, true
			case *LabelledOld:
				if x.OldLabel() == LabelledOldObj.LhsOldLabel() && !c.InsideWandStatus().IsRight() {
					s = rt.Append(s, NewConsistencyError("Wands may use the old[lhs]-expression on the rhs and in their proof script only.", x.Pos()))
					return struct{}{}, true
				}
			}
			return struct{}{}, false
		}
	})

	return s
}

type InsideWandStatus struct{ isInside, isLeft, isRight bool }

func NewInsideWandStatus(isInside bool, isLeft bool, isRight bool) *InsideWandStatus {
	rt.Assert(!(isLeft || isRight) || isInside, func() string { return "Inconsistent status" })
	return &InsideWandStatus{isInside, isLeft, isRight}
}

func (x *InsideWandStatus) IsInside() bool { return x.isInside }
func (x *InsideWandStatus) IsLeft() bool   { return x.isLeft }
func (x *InsideWandStatus) IsRight() bool  { return x.isRight }

type InsideWandStatusObjT struct{ no, yes, left, right *InsideWandStatus }

var InsideWandStatusObj = &InsideWandStatusObjT{
	no:    NewInsideWandStatus(false, false, false),
	yes:   NewInsideWandStatus(true, false, false),
	left:  NewInsideWandStatus(true, true, false),
	right: NewInsideWandStatus(true, false, true),
}

func (x *InsideWandStatusObjT) No() *InsideWandStatus    { return x.no }
func (x *InsideWandStatusObjT) Yes() *InsideWandStatus   { return x.yes }
func (x *InsideWandStatusObjT) Left() *InsideWandStatus  { return x.left }
func (x *InsideWandStatusObjT) Right() *InsideWandStatus { return x.right }

// Context for context dependent consistency checking.
type Consistency_Context struct {
	program                     *Program
	insideWandStatus            *InsideWandStatus
	insideAccessPredicateStatus bool
}

func NewConsistency_Context(program *Program, insideWandStatus *InsideWandStatus, insideAccessPredicateStatus bool) *Consistency_Context {
	return &Consistency_Context{program, insideWandStatus, insideAccessPredicateStatus}
}

// withInsideWandStatus is copy(insideWandStatus = s).
func (x *Consistency_Context) withInsideWandStatus(s *InsideWandStatus) *Consistency_Context {
	return NewConsistency_Context(x.program, s, x.insideAccessPredicateStatus)
}

func (x *Consistency_Context) Program() *Program                   { return x.program }
func (x *Consistency_Context) InsideWandStatus() *InsideWandStatus { return x.insideWandStatus }
func (x *Consistency_Context) InsideAccessPredicateStatus() bool   { return x.insideAccessPredicateStatus }
func (*Consistency_Context) ProductPrefix() string                 { return "Context" }
func (x *Consistency_Context) ProductElements() []any {
	return []any{x.program, x.insideWandStatus, x.insideAccessPredicateStatus}
}
