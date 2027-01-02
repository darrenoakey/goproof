// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/Expressions.scala

package silver

import (
	"math/big"

	"gobra-direct/viper/rt"
)

// Utility methods for expressions.
type ExpressionsT struct{ _ byte }

var Expressions = &ExpressionsT{}

func (o *ExpressionsT) IsPure(e Exp) bool {
	switch x := e.(type) {
	case AccessPredicate: // includes MagicWand
		return false
	case UnExp:
		return o.IsPure(x.Exp())
	case *InhaleExhaleExp:
		return o.IsPure(x.In()) && o.IsPure(x.Ex())
	case BinExp:
		return o.IsPure(x.Left()) && o.IsPure(x.Right())
	case *CondExp:
		return o.IsPure(x.Cond()) && o.IsPure(x.Thn()) && o.IsPure(x.Els())
	case *Unfolding:
		return o.IsPure(x.Body())
	case *Applying:
		return o.IsPure(x.Body())
	case *Asserting:
		return o.IsPure(x.Body())
	case QuantifiedExp:
		return o.IsPure(x.Exp())
	case *Let:
		return o.IsPure(x.Body())
	case ExtensionExp:
		return x.ExtensionIsPure()
	case Literal, PermExp, *FuncApp, *DomainFuncApp, *BackendFuncApp, LocationAccess, AbstractLocalVar, SeqExp, SetExp, MultisetExp, MapExp, *ForPerm:
		return true
	}
	panic(rt.NewMatchError(e))
}

func (o *ExpressionsT) IsTopLevelHeapDependent(e Exp, p *Program) bool {
	switch x := e.(type) {
	case AccessPredicate, LocationAccess:
		return true
	case *FuncApp:
		return o.CouldBeHeapDependent(rt.As[*Function](x.Func()(p)), p)
	}
	return false
}

func (o *ExpressionsT) IsHeapDependent(e Exp, p *Program) bool {
	return Node_ExistsDefined(e, func(n Node) (struct{}, bool) {
		// note: type of existsDefined doesn't guarantee we will only see Exp-typed nodes, but these are the transitive subnodes of e
		ee, ok := n.(Exp)
		return struct{}{}, ok && o.IsTopLevelHeapDependent(ee, p)
	})
}

func (o *ExpressionsT) DependsOnCurrentHeap(e Exp, p *Program, treatMagicWandStatesAsCurrentStates bool) bool {
	depends := false
	var goFunc func(root Exp, p *Program, inCurrentState bool)
	goFunc = func(root Exp, p *Program, inCurrentState bool) {
		Node_VisitWithContextManually(root, inCurrentState, func(currentState bool) rt.PF[Node, struct{}] {
			return func(n Node) (struct{}, bool) {
				if lo, ok := n.(*LabelledOld); ok && lo.OldLabel() == LabelledOldObj.LhsOldLabel() {
					if treatMagicWandStatesAsCurrentStates {
						goFunc(lo.Exp(), p, true)
					} // else do nothing; if we're under some kind of old expression, nothing can depend on the current state
					return struct{}{}, true
				}
				if old, ok := n.(OldExp); ok { // any other old expression never counts as the current state
					if treatMagicWandStatesAsCurrentStates { // we should recurse just in case we hit a nested old[lhs](..)
						goFunc(old.Exp(), p, false)
					} // else do nothing; if we're under some kind of old expression, nothing can depend on the current state
					return struct{}{}, true
				}
				ee, ok := n.(Exp)
				if !ok {
					return struct{}{}, false
				}
				if currentState && o.IsTopLevelHeapDependent(root, p) { // this also catches resources
					depends = true // we're done
				} else {
					for _, sub := range ee.SubExps() {
						if !depends {
							goFunc(sub, p, currentState)
						}
					}
				}
				return struct{}{}, true
			}
		})
	}
	goFunc(e, p, true)
	return depends
}

func (o *ExpressionsT) CouldBeHeapDependent(f *Function, p *Program) bool {
	return rt.Exists(f.Pres(), func(e Exp) bool { return o.IsHeapDependent(e, p) })
}

func (o *ExpressionsT) AsBooleanExp(e Exp) Exp {
	return rt.As[Exp](e.Transform(func(n Node) (Node, bool) {
		switch x := n.(type) {
		case AccessPredicate: // includes MagicWand
			return NewTrueLit(NoPosition, NoInfo, NoTrafos), true
		case *Forall:
			return NewForall(x.Variables(), x.Triggers(), o.AsBooleanExp(x.Exp()), x.Pos(), x.Info(), x.ErrT()), true
		case *Unfolding:
			return o.AsBooleanExp(x.Body()), true
		case *Applying:
			return o.AsBooleanExp(x.Body()), true
		case *Asserting:
			return NewAsserting(o.AsBooleanExp(x.A()), o.AsBooleanExp(x.Body()), x.Pos(), x.Info(), x.ErrT()), true
		}
		return nil, false
	}, Traverse.Innermost()))
}

// Returns only the functional parts of an expression.
// Note: Result is likely not self-framing.
func (o *ExpressionsT) AsPureFragment(e Exp) rt.Option[Exp] { return o.asFragment(e, true) }

// Returns only the access/permission parts of an expression.
// Note: Result may not be well-defined on its own if functional properties are dropped,
// e.g. index bounds in QPs.
func (o *ExpressionsT) AsAccessFragment(e Exp) rt.Option[Exp] { return o.asFragment(e, false) }

func (o *ExpressionsT) asFragment(e Exp, pureFragment bool) rt.Option[Exp] {
	rec := func(e2 Exp) rt.Option[Exp] { return o.asFragment(e2, pureFragment) }
	someIf := func(cond bool) rt.Option[Exp] {
		if cond {
			return rt.Some(e)
		}
		return rt.None[Exp]()
	}
	switch x := e.(type) {
	case AccessPredicate:
		return someIf(!pureFragment)
	case *InhaleExhaleExp:
		return rec(x.In()).FlatMap(func(in2 Exp) rt.Option[Exp] {
			return rec(x.Ex()).Map(func(ex2 Exp) Exp { return NewInhaleExhaleExp(in2, ex2, x.Pos(), x.Info(), x.ErrT()) })
		})
	case *Implies:
		return rec(x.Right()).Map(func(r Exp) Exp { return NewImplies(x.Left(), r, x.Pos(), x.Info(), x.ErrT()) })
	case *And:
		left, right := rec(x.Left()), rec(x.Right())
		switch {
		case left.IsDefined() && right.IsDefined():
			return rt.Some[Exp](NewAnd(left.Get(), right.Get(), x.Pos(), x.Info(), x.ErrT()))
		case left.IsDefined():
			return left
		}
		return right
	case *CondExp:
		cond, thn, els := x.Cond(), rec(x.Thn()), rec(x.Els())
		switch {
		case thn.IsDefined() && els.IsDefined():
			return rt.Some[Exp](NewCondExp(cond, thn.Get(), els.Get(), x.Pos(), x.Info(), x.ErrT()))
		case thn.IsDefined():
			return rt.Some[Exp](NewImplies(cond, thn.Get(), x.Pos(), x.Info(), x.ErrT()))
		case els.IsDefined():
			return rt.Some[Exp](NewImplies(NewNot(cond, cond.Pos(), cond.Info(), cond.ErrT()), els.Get(), x.Pos(), x.Info(), x.ErrT()))
		}
		return rt.None[Exp]()
	case *Unfolding:
		return rec(x.Body()).Map(func(b Exp) Exp { return NewUnfolding(x.Acc(), b, x.Pos(), x.Info(), x.ErrT()) })
	case *Applying:
		return rec(x.Body()).Map(func(b Exp) Exp { return NewApplying(x.Wand(), b, x.Pos(), x.Info(), x.ErrT()) })
	case *Asserting:
		return rec(x.Body()).Map(func(b Exp) Exp { return NewAsserting(x.A(), b, x.Pos(), x.Info(), x.ErrT()) })
	case *Let:
		return rec(x.Body()).Map(func(b Exp) Exp { return NewLet(x.Variable(), x.Exp(), b, x.Pos(), x.Info(), x.ErrT()) })
	case *Forall:
		return rec(x.Exp()).Map(func(b Exp) Exp {
			return NewForall(x.Variables(), x.Triggers(), b, x.Pos(), x.Info(), x.ErrT())
		})
	case *Exists:
		return rec(x.Exp()).Map(func(b Exp) Exp {
			return NewExists(x.Variables(), x.Triggers(), b, x.Pos(), x.Info(), x.ErrT())
		})
	case ExtensionExp:
		return someIf(x.ExtensionIsPure() == pureFragment)
	case Literal, AbstractLocalVar, BinExp, UnExp, LocationAccess, PermExp, *ForPerm, FuncLikeApp, SeqExp, SetExp, MultisetExp, MapExp:
		return someIf(pureFragment)
	}
	panic(rt.NewMatchError(e))
}

func (*ExpressionsT) WhenInhaling(e Exp) Exp {
	return rt.As[Exp](e.Transform(func(n Node) (Node, bool) {
		if ie, ok := n.(*InhaleExhaleExp); ok {
			return ie.In(), true
		}
		return nil, false
	}, Traverse.BottomUp()))
}

func (*ExpressionsT) WhenExhaling(e Exp) Exp {
	return rt.As[Exp](e.Transform(func(n Node) (Node, bool) {
		if ie, ok := n.(*InhaleExhaleExp); ok {
			return ie.Ex(), true
		}
		return nil, false
	}, Traverse.BottomUp()))
}

func (*ExpressionsT) Contains[T Node](expressions []Exp) bool {
	return rt.Exists(expressions, func(e Exp) bool { return Node_Contains2[T](e) })
}

// collects the free variables in an expression
func (o *ExpressionsT) FreeVariables(e Exp) rt.Set[AbstractLocalVar] {
	return o.FreeVariablesExcluding2(e, rt.EmptySet[AbstractLocalVar]())
}

// collects the free variables in an expression, *excluding* a given sequence of variables to ignore
func (o *ExpressionsT) FreeVariablesExcluding(e Exp, toIgnore []AbstractLocalVar) rt.Set[AbstractLocalVar] {
	return o.FreeVariablesExcluding2(e, rt.SetOf(toIgnore...))
}

// collects the free variables in an expression, *excluding* a given set of variables to ignore
func (o *ExpressionsT) FreeVariablesExcluding2(e Exp, toIgnore rt.Set[AbstractLocalVar]) rt.Set[AbstractLocalVar] {
	return rt.SetOf(rt.Flatten(Node_ShallowCollect(e, func(n Node) ([]AbstractLocalVar, bool) {
		switch x := n.(type) {
		case *Let:
			return o.FreeVariablesExcluding2(x.Exp(), toIgnore).Union(
				o.FreeVariablesExcluding2(x.Body(), toIgnore.Plus(x.Variable().LocalVar()))).ToSeq(), true
		case QuantifiedExp:
			ignoring := toIgnore.PlusAll(rt.Map1(x.Variables(), func(v *LocalVarDecl) AbstractLocalVar { return v.LocalVar() }))
			return rt.FlatMap(x.SubExps(), func(s Exp) []AbstractLocalVar {
				return o.FreeVariablesExcluding2(s, ignoring).ToSeq()
			}), true
		case AbstractLocalVar:
			if !toIgnore.Contains(x) {
				return []AbstractLocalVar{x}, true
			}
		}
		return nil, false
	}))...)
}

// Collects all variables that are actually contained in the given node, filtering out let-variables
// as well as variables used in expressions bound to let-variables which are not used in the let body.
func (o *ExpressionsT) GetContainedVariablesExcludingLet(e Node) rt.Set[*LocalVar] {
	return rt.SetOf(rt.Flatten(Visitor.DeepCollect([]Node{e}, func(n Node) []Node {
		if _, ok := n.(*Let); ok {
			return nil
		}
		return Nodes.Subnodes(n)
	}, func(n Node) ([]*LocalVar, bool) {
		switch x := n.(type) {
		case *LocalVar:
			return []*LocalVar{x}, true
		case *Let:
			v := x.Variable().LocalVar()
			bodyVars := o.GetContainedVariablesExcludingLet(x.Body())
			if bodyVars.Contains(v) {
				return bodyVars.Minus(v).Union(o.GetContainedVariablesExcludingLet(x.Exp())).ToSeq(), true
			}
			return bodyVars.Minus(v).ToSeq(), true
		}
		return nil, false
	}))...)
}

// In an expression, rename a list (domain) of variables with given (range) variables.
func (*ExpressionsT) RenameVariables[E Exp](exp E, domain []AbstractLocalVar, range_ []AbstractLocalVar) E {
	argNames := rt.ZipWithIndex(rt.Map1(domain, AbstractLocalVar.Name))

	actualArg := func(formalArg string) rt.Option[AbstractLocalVar] {
		return rt.Find(argNames, func(x rt.Tuple2[string, int]) bool { return x.F1 == formalArg }).Map(
			func(x rt.Tuple2[string, int]) AbstractLocalVar { return range_[x.F2] })
	}

	return rt.As[E](exp.Transform(func(n Node) (Node, bool) {
		switch x := n.(type) {
		case AbstractLocalVar:
			if a, ok := actualArg(x.Name()).Unpack(); ok {
				return a, true
			}
		case *LocalVarDecl:
			if a, ok := actualArg(x.Name()).Unpack(); ok {
				return NewLocalVarDecl(a.Name(), x.Typ(), x.Pos(), x.Info(), NoTrafos), true
			}
		}
		return nil, false
	}, Traverse.Innermost()))
}

// In an expression, instantiate a list of variables with given expressions.
func (*ExpressionsT) InstantiateVariables[E Exp](exp E, variables []AbstractLocalVar, values []Exp) E {
	rt.Assert(len(variables) == len(values), func() string {
		return "The amount of values must match the amount of variables they are replacing"
	})
	return Sanitizer.ReplaceFreeVariablesInExpression(exp, rt.MapOf(rt.Zip(rt.Map1(variables, AbstractLocalVar.Name), values)...), rt.EmptySet[string]())
}

// See http://stackoverflow.com/a/4982668 for why the implicit is here.
func (*ExpressionsT) InstantiateVariables2[E Exp](exp E, variables []*LocalVarDecl, values []Exp, scope rt.Set[string]) E {
	rt.Assert(len(variables) == len(values), func() string {
		return "The amount of values must match the amount of variables they are replacing"
	})
	names := rt.Map1(variables, func(v *LocalVarDecl) string { return v.LocalVar().Name() })
	return Sanitizer.ReplaceFreeVariablesInExpression(exp, rt.MapOf(rt.Zip(names, values)...), scope)
}

func (*ExpressionsT) SubExps(e Exp) []Exp { return rt.CollectType[Exp](e.Subnodes()) }

func (*ExpressionsT) ContainsPermissionIntrospection(e Exp) bool {
	return rt.Exists(e.Iterator(), func(n Node) bool {
		switch n.(type) {
		case *CurrentPerm, *ForPerm:
			return true
		}
		return false
	})
}

func (o *ExpressionsT) IsKnownWellDefined(e Exp, program rt.Option[*Program]) bool {
	known := func(e Exp) bool { return o.IsKnownWellDefined(e, program) }
	switch x := e.(type) {
	case *FieldAccessPredicate:
		// Extra case for field access predicates because the contained field access does NOT require already having the field permission.
		return known(rt.As[*FieldAccess](x.Loc()).Rcv()) && x.PermExp().Forall(known)
	case *FieldAccess, *Unfolding, *Applying, *Asserting:
		return false
	case *SeqIndex, *MapLookup:
		return false
	case *Div, *Mod:
		return false
	case *FuncApp:
		if p, ok := program.Unpack(); ok {
			return len(p.FindFunction(x.Funcname()).Pres()) == 0 && rt.Forall(x.Args(), known)
		}
		return false // conservative
	}
	return rt.Forall(e.SubExps(), known)
}

// note: dependency on program for looking up function preconditions
func (o *ExpressionsT) ProofObligations(e Exp) func(*Program) []Exp {
	return func(prog *Program) []Exp {
		return Node_ReduceTree(e, func(n Node, subConds [][]Exp) []Exp {
			var p Position = NoPosition
			if positioned, ok := n.(Positioned); ok {
				p = positioned.Pos()
			}
			zero := func() Exp { return NewIntLit(big.NewInt(0), p, NoInfo, NoTrafos) }
			// Conditions for the current node.
			var conds []Exp
			switch x := n.(type) {
			case *FieldAccess:
				conds = []Exp{
					NewNeCmp(x.Rcv(), NewNullLit(p, NoInfo, NoTrafos), p, NoInfo, NoTrafos),
					NewFieldAccessPredicate(x, rt.Some[Exp](NewWildcardPerm(p, NoInfo, NoTrafos)), p, NoInfo, NoTrafos)}
			case *FuncApp:
				conds = prog.FindFunction(x.Funcname()).Pres()
			case *Div:
				conds = []Exp{NewNeCmp(x.Right(), zero(), p, NoInfo, NoTrafos)}
			case *Mod:
				conds = []Exp{NewNeCmp(x.Right(), zero(), p, NoInfo, NoTrafos)}
			case *SeqIndex:
				conds = []Exp{
					NewGeCmp(x.Idx(), zero(), p, NoInfo, NoTrafos),
					NewLtCmp(x.Idx(), NewSeqLength(x.S(), p, NoInfo, NoTrafos), p, NoInfo, NoTrafos)}
			case *MapLookup:
				conds = []Exp{NewMapContains(x.Key(), x.Base(), p, NoInfo, NoTrafos)}
			case *Unfolding:
				conds = []Exp{x.Acc()}
			case *Applying:
				conds = []Exp{x.Wand()}
			case *Asserting:
				conds = []Exp{x.A()}
			}
			// Only use non-trivial conditions for the subnodes.
			nonTrivialSubConds := rt.Map1(subConds, func(m []Exp) []Exp {
				return rt.Filter(m, func(c Exp) bool { return !rt.Equal(c, NewTrueLit(NoPosition, NoInfo, NoTrafos)) })
			})
			// parts destructures the conditions of k subexpressions followed by those of the node's type, which has none.
			parts := func(k int) [][]Exp {
				if len(nonTrivialSubConds) != k+1 || len(nonTrivialSubConds[k]) != 0 {
					panic(rt.NewMatchError(nonTrivialSubConds))
				}
				return nonTrivialSubConds
			}
			// Combine the conditions of the subnodes depending on what node we currently have.
			var finalSubConds []Exp
			switch x := n.(type) {
			case *And:
				c := parts(2)
				finalSubConds = o.ReduceAndProofObs(x.Left(), c[0], c[1], p)
			case *Implies:
				c := parts(2)
				finalSubConds = o.ReduceImpliesProofObs(x.Left(), c[0], c[1], p)
			case *Or:
				c := parts(2)
				finalSubConds = o.ReduceOrProofObs(x.Left(), c[0], c[1], p)
			case *CondExp:
				c := parts(3)
				finalSubConds = o.ReduceCondExpProofObs(x.Cond(), c[0], c[1], c[2], p)
			default:
				finalSubConds = rt.Flatten(subConds)
			}
			// The condition of the current node has to be at the end because the subtrees have to be well-formed first.
			return rt.Concat(finalSubConds, conds)
		})
	}
}

// expressionsConjoin is `conds reduce ((a, b) => And(a, b)(p))`.
func expressionsConjoin(conds []Exp, p Position) Exp {
	return rt.ReduceLeft(conds, func(a Exp, b Exp) Exp { return NewAnd(a, b, p, NoInfo, NoTrafos) })
}

// Calculates the proof obligations for a conditional expression given the proof obligations of the subexpressions.
func (*ExpressionsT) ReduceCondExpProofObs(cond Exp, condConds []Exp, thenConds []Exp, elseConds []Exp, p Position) []Exp {
	var guardedBodyConds []Exp
	if len(thenConds) != 0 || len(elseConds) != 0 {
		var combinedThenCond, combinedElseCond Exp = NewTrueLit(p, NoInfo, NoTrafos), NewTrueLit(p, NoInfo, NoTrafos)
		if len(thenConds) != 0 {
			combinedThenCond = expressionsConjoin(thenConds, p)
		}
		if len(elseConds) != 0 {
			combinedElseCond = expressionsConjoin(elseConds, p)
		}
		guardedBodyConds = []Exp{NewCondExp(cond, combinedThenCond, combinedElseCond, p, NoInfo, NoTrafos)}
	}
	return rt.Concat(condConds, guardedBodyConds)
}

// Calculates the proof obligations of an implication given the proof obligations of the subexpressions.
func (o *ExpressionsT) ReduceImpliesProofObs(left Exp, leftConds []Exp, rightConds []Exp, p Position) []Exp {
	return o.ReduceLazyBinOpProofObs(left, leftConds, rightConds, p)
}

// Calculates the proof obligations of an implication given the proof obligations of the subexpressions.
func (o *ExpressionsT) ReduceAndProofObs(left Exp, leftConds []Exp, rightConds []Exp, p Position) []Exp {
	// We want to make the proof obligations as weak as possible, but we cannot use access predicates as guards,
	// so we need to remove them and make the guard weaker. This makes the proof obligations slightly too strong,
	// but it is the best we can do.
	guard := o.AsBooleanExp(left)
	return o.ReduceLazyBinOpProofObs(guard, leftConds, rightConds, p)
}

// Calculates the proof obligations of an implication given the proof obligations of the subexpressions.
func (o *ExpressionsT) ReduceOrProofObs(left Exp, leftConds []Exp, rightConds []Exp, p Position) []Exp {
	return o.ReduceLazyBinOpProofObs(NewNot(left, p, NoInfo, NoTrafos), leftConds, rightConds, p)
}

// Calculates the proof obligations of a binary expression which has a second half which will only be evaluated
// if `evalCond` is true given the proof obligations of the subexpressions.
func (*ExpressionsT) ReduceLazyBinOpProofObs(evalCond Exp, leftConds []Exp, rightConds []Exp, p Position) []Exp {
	var guardedRightConds []Exp
	if len(rightConds) != 0 {
		combinedRightCond := expressionsConjoin(rightConds, p)
		guardedRightConds = []Exp{NewImplies(evalCond, combinedRightCond, p, NoInfo, NoTrafos)}
	}
	return rt.Concat(leftConds, guardedRightConds)
}

func (*ExpressionsT) IsForbiddenInTrigger(n Node) bool {
	switch x := n.(type) {
	case ForbiddenInTrigger:
		return true
	case ExtensionExp:
		return x.ExtensionIsForbiddenInTrigger()
	}
	return false
}

// See [[viper.silver.ast.utility.Triggers.TriggerGeneration.generateTriggerSetGroups]]
func (*ExpressionsT) GenerateTriggerGroups(exp QuantifiedExp, tg TriggerGeneration) []rt.Tuple2[[]*TriggerSet[Exp], []*LocalVarDecl] {
	vars := rt.Map1(exp.Variables(), func(v *LocalVarDecl) *LocalVar { return v.LocalVar() })
	return rt.Map1(tg.GenerateTriggerSetGroups(vars, exp.Exp()), func(g rt.Tuple2[[]*TriggerSet[Exp], []*LocalVar]) rt.Tuple2[[]*TriggerSet[Exp], []*LocalVarDecl] {
		return rt.T2(g.F1, rt.Map1(g.F2, func(v *LocalVar) *LocalVarDecl {
			return NewLocalVarDecl(v.Name(), v.Typ(), NoPosition, NoInfo, NoTrafos)
		}))
	})
}

// Returns the first group of trigger sets (together with newly introduced
// variables) returned by [[Expressions.generateTriggerGroups]], or `None`
// if the latter didn't return any group.
func (o *ExpressionsT) GenerateTriggerSet(exp QuantifiedExp, tg TriggerGeneration) rt.Option[rt.Tuple2[[]*LocalVarDecl, []*TriggerSet[Exp]]] {
	type group = rt.Tuple2[[]*TriggerSet[Exp], []*LocalVarDecl]
	gen := o.GenerateTriggerGroups(exp, tg)
	if len(gen) == 0 {
		return rt.None[rt.Tuple2[[]*LocalVarDecl, []*TriggerSet[Exp]]]()
	}
	withoutExtraVariables := func(pair group) bool { return len(pair.F2) == 0 }
	if pair, ok := rt.Find(gen, withoutExtraVariables).Unpack(); ok {
		return rt.Some(rt.T2(exp.Variables(), pair.F1))
	}
	if exp.IsPure() {
		triggers, extraVariables := gen[0].F1, gen[0].F2 // somewhat arbitrarily take the first choice
		return rt.Some(rt.T2(rt.Concat(exp.Variables(), extraVariables), triggers))
	}
	if candidate, ok := rt.Find(gen, withoutExtraVariables).Unpack(); ok {
		return rt.Some(rt.T2(exp.Variables(), candidate.F1))
	} // extra variables cannot be added to quantified permissions, since we don't support nested quantification, yet
	return rt.None[rt.Tuple2[[]*LocalVarDecl, []*TriggerSet[Exp]]]()
}

// Returns the top-level conjuncts of the given expression.
func (o *ExpressionsT) TopLevelConjuncts(e Exp) []Exp {
	if and, ok := e.(*And); ok {
		return rt.Concat(o.TopLevelConjuncts(and.Left()), o.TopLevelConjuncts(and.Right()))
	}
	return []Exp{e}
}
