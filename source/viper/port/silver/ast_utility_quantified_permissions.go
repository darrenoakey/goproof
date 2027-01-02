// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/QuantifiedPermissions.scala

package silver

import "gobra-direct/viper/rt"

// QuantifiedPermissionsT is the object QuantifiedPermissions: utility methods for quantified predicate permissions.
type QuantifiedPermissionsT struct{ _ byte }

var QuantifiedPermissions = &QuantifiedPermissionsT{}

// QuantifiedPermissionAssertionT: Utility methods for matching on quantified permission assertions.
// Decomposes a quantifier of the shape (with quantified variables xs)
//
//	`forall xs :: c(xs) ==> acc(...)“
//
// into a tuple with the following elements:
//  1. matched forall node
//  2. condition `c(xs)“
//  3. accessibility predicate `acc(...)`
//
// The implication is optional: if the quantifier body consists of an accessibility
// predicate only, then the returned condition will be a [[TrueLit]].
type QuantifiedPermissionAssertionT struct{ _ byte }

var QuantifiedPermissionAssertion = &QuantifiedPermissionAssertionT{}

func (*QuantifiedPermissionAssertionT) Unapply(forall *Forall) rt.Option[rt.Tuple3[*Forall, Exp, AccessPredicate]] {
	if m, ok := SourceQuantifiedPermissionAssertion.Unapply(forall).Unpack(); ok && rt.Equal(forall, m.F1) {
		if res, ok := m.F2.Right().(AccessPredicate); ok {
			return rt.Some(rt.T3(forall, m.F2.Left(), res))
		}
	}
	return rt.None[rt.Tuple3[*Forall, Exp, AccessPredicate]]()
}

type SourceQuantifiedPermissionAssertionT struct{ _ byte }

var SourceQuantifiedPermissionAssertion = &SourceQuantifiedPermissionAssertionT{}

func (*SourceQuantifiedPermissionAssertionT) Unapply(forall *Forall) rt.Option[rt.Tuple2[*Forall, *Implies]] {
	if forall == nil {
		return rt.None[rt.Tuple2[*Forall, *Implies]]()
	}
	switch expr := forall.Exp().(type) {
	case *Implies:
		return rt.Some(rt.T2(forall, expr))
	default:
		return rt.Some(rt.T2(forall, NewImplies(BoolLitObj.Apply(true, forall.Pos(), forall.Info(), forall.ErrT()), expr, forall.Pos(), forall.Info(), forall.ErrT())))
	}
}

// quantifiedPermissionsAcc is the pattern `QuantifiedPermissionAssertion(_, _, acc: A)` on a Node.
func quantifiedPermissionsAcc[A AccessPredicate](n Node) (acc A, ok bool) {
	forall, isForall := n.(*Forall)
	if !isForall {
		return acc, false
	}
	m, matched := QuantifiedPermissionAssertion.Unapply(forall).Unpack()
	if !matched {
		return acc, false
	}
	acc, ok = m.F3.(A)
	return acc, ok
}

// quantifiedPermissionsTriggers is the pattern `Forall(_, triggers, _)` followed by `Exists(_, triggers, _)`.
func quantifiedPermissionsTriggers(n Node) ([]*Trigger, bool) {
	switch q := n.(type) {
	case *Forall:
		return q.Triggers(), true
	case *Exists:
		return q.Triggers(), true
	}
	return nil, false
}

// quantifiedPermissionsExps is `triggers flatMap (_.exps)`.
func quantifiedPermissionsExps(triggers []*Trigger) []Exp {
	return rt.FlatMap(triggers, func(t *Trigger) []Exp { return t.Exps() })
}

/* TODO: Computing the set of quantified fields would probably benefit from caching
 *       the (sub)results per member. Ideally, it would be possible to retrieve the
 *       (cached) results from the members themselves,
 *       e.g. someMethod.quantifiedFields.
 */

func (o *QuantifiedPermissionsT) QuantifiedFields(root Member, program *Program) rt.Set[*Field] {
	collected := rt.NewMutSet[*Field]()

	findQFields := func(n Node) {
		Node_Visit(n, func(n Node) (struct{}, bool) {
			if acc, ok := quantifiedPermissionsAcc[*FieldAccessPredicate](n); ok {
				collected.Add(rt.As[*FieldAccess](acc.Loc()).Field())
				return struct{}{}, true
			}
			if triggers, ok := quantifiedPermissionsTriggers(n); ok {
				collected.AddAll(rt.Collect(quantifiedPermissionsExps(triggers), func(e Exp) (*Field, bool) {
					if fa, ok := e.(*FieldAccess); ok {
						return fa.Field(), true
					}
					return nil, false
				}))
				return struct{}{}, true
			}
			return struct{}{}, false
		})
	}

	o.collectInDependencies(root, findQFields, program)

	return collected.ToSet()
}

func (o *QuantifiedPermissionsT) QuantifiedPredicates(root Member, program *Program) rt.Set[*Predicate] {
	collected := rt.NewMutSet[*Predicate]()

	findQPredicates := func(n Node) {
		Node_Visit(n, func(n Node) (struct{}, bool) {
			if acc, ok := quantifiedPermissionsAcc[*PredicateAccessPredicate](n); ok {
				collected.Add(program.FindPredicate(rt.As[*PredicateAccess](acc.Loc()).PredicateName()))
				return struct{}{}, true
			}
			if triggers, ok := quantifiedPermissionsTriggers(n); ok {
				collected.AddAll(rt.Collect(quantifiedPermissionsExps(triggers), func(e Exp) (*Predicate, bool) {
					if pa, ok := e.(*PredicateAccess); ok {
						return rt.As[*Predicate](pa.Loc(program)), true
					}
					return nil, false
				}))
				return struct{}{}, true
			}
			return struct{}{}, false
		})
	}

	o.collectInDependencies(root, findQPredicates, program)

	return collected.ToSet()
}

func (o *QuantifiedPermissionsT) ResourceTriggers(root Member, program *Program) rt.Set[Resource] {
	collected := rt.NewMutSet[Resource]()

	extractResources := func(triggers []*Trigger) {
		for _, t := range triggers {
			for _, e := range t.Exps() {
				if r, ok := e.(ResourceAccess); ok {
					collected.Add(r.Res(program))
				}
			}
		}
	}

	findResourceTriggers := func(n Node) {
		Node_Visit(n, func(n Node) (struct{}, bool) {
			triggers, ok := quantifiedPermissionsTriggers(n)
			if ok {
				extractResources(triggers)
			}
			return struct{}{}, ok
		})
	}

	o.collectInDependencies(root, findResourceTriggers, program)

	return collected.ToSet()
}

// QuantifiedMagicWands: TODO: Should this be done per member like quantified fields and predicates?
func (*QuantifiedPermissionsT) QuantifiedMagicWands(root Node, program *Program) rt.Set[*MagicWand] {
	return rt.SetOf(rt.Flatten(rt.Collect(root.Iterator(), func(n Node) ([]*MagicWand, bool) {
		if wand, ok := quantifiedPermissionsAcc[*MagicWand](n); ok {
			return []*MagicWand{wand.Structure(program, false)}, true
		}
		if triggers, ok := quantifiedPermissionsTriggers(n); ok {
			return rt.Collect(quantifiedPermissionsExps(triggers), func(e Exp) (*MagicWand, bool) {
				if wand, ok := e.(*MagicWand); ok {
					return wand.Structure(program, false), true
				}
				return nil, false
			}), true
		}
		return nil, false
	}))...)
}

func (o *QuantifiedPermissionsT) collectInDependencies(root Member, collect func(Node), program *Program) {
	visited := rt.NewMutSet[Member]()
	toVisit := rt.NewBuffer[Member]()

	toVisit.Append(root)

	toVisit.Append(Nodes.ReferencedMembers(root, program)...)

	o.doCollectInDependencies(toVisit, root, collect, visited, program)
}

func (*QuantifiedPermissionsT) doCollectInDependencies(toVisit *rt.Buffer[Member],
	root Member,
	collect func(Node),
	visited *rt.MutSet[Member],
	program *Program) {

	for toVisit.NonEmpty() {
		currentRoot := toVisit.Dequeue()

		relevantNodes := []Node{currentRoot}
		if !rt.Equal(currentRoot, root) {
			switch m := currentRoot.(type) {
			case *Method:
				// use only specification of called methods
				relevantNodes = rt.Up[Node](rt.Concat(m.Pres(), m.Posts()))
			case *Function:
				// use only specification of called functions
				relevantNodes = rt.Up[Node](rt.Concat(m.Pres(), m.Posts()))
			}
		}

		visited.Add(currentRoot)

		for _, n := range relevantNodes {
			collect(n)
			for _, m := range Nodes.ReferencedMembers(n, program) {
				if !visited.Contains(m) {
					toVisit.Append(m)
				}
			}

		}
	}
}

func (o *QuantifiedPermissionsT) DesugarSourceQuantifiedPermissionSyntax(source *Forall) []Exp {
	sourceIn := rt.As[*Forall](source.WhenInhaling())
	if rt.Equal(sourceIn, source) {
		return rt.Up[Exp](o.DoDesugarSourceQuantifiedPermissionSyntax(source))
	}
	sourceEx := rt.As[*Forall](source.WhenExhaling())
	resIn := o.DoDesugarSourceQuantifiedPermissionSyntax(sourceIn)
	resEx := o.DoDesugarSourceQuantifiedPermissionSyntax(sourceEx)
	return rt.Concat(
		rt.Map1(resIn, func(e *Forall) Exp {
			return NewInhaleExhaleExp(e, NewTrueLit(source.Pos(), source.Info(), NoTrafos), source.Pos(), source.Info(), NoTrafos)
		}),
		rt.Map1(resEx, func(e *Forall) Exp {
			return NewInhaleExhaleExp(NewTrueLit(source.Pos(), source.Info(), NoTrafos), e, source.Pos(), source.Info(), NoTrafos)
		}))
}

func (o *QuantifiedPermissionsT) DoDesugarSourceQuantifiedPermissionSyntax(source *Forall) []*Forall {

	// attachMeta: Scala's defaults are pos = source.pos, info = source.info, errT = NoTrafos
	attachMeta := func(variables []*LocalVarDecl, triggers []*Trigger, exp Exp, _pos Position, _info Info, _errT ErrorTrafo) *Forall {
		createForall := func(pos Position, info Info, errT ErrorTrafo) *Forall {
			return NewForall(variables, triggers, exp, pos, info, errT)
		}
		finalInfo := MakeInfoPair.Apply(DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(createForall(_pos, _info, _errT)), _info)
		return createForall(_pos, finalInfo, _errT)
	}
	attachMetaDefault := func(variables []*LocalVarDecl, triggers []*Trigger, exp Exp) *Forall {
		return attachMeta(variables, triggers, exp, source.Pos(), source.Info(), NoTrafos)
	}

	matched, isSource := SourceQuantifiedPermissionAssertion.Unapply(source).Unpack()
	if !isSource || matched.F2.Right().IsPure() {
		/* Source forall does not denote a quantified permission assertion;
		 * no desugaring necessary
		 */
		return []*Forall{source}
	}
	cond, rhs := matched.F2.Left(), matched.F2.Right()

	/* Source forall denotes a quantified permission assertion that potentially
	 * needs to be desugared
	 */
	vars := source.Variables()
	triggers := source.Triggers()

	switch r := rhs.(type) {
	case *And:
		/* RHS is a conjunction; split into two foralls and recursively rewrite these */
		e0, e1 := r.Left(), r.Right()

		foralls0 := o.DoDesugarSourceQuantifiedPermissionSyntax(
			attachMetaDefault(
				vars,
				triggers,
				NewImplies(cond, e0, rhs.Pos(), rhs.Info(), NoTrafos)))

		foralls1 := o.DoDesugarSourceQuantifiedPermissionSyntax(
			attachMetaDefault(
				vars,
				triggers,
				NewImplies(cond, e1, rhs.Pos(), rhs.Info(), NoTrafos)))

		return rt.Concat(foralls0, foralls1)

	case *Implies:
		/* RHS is an implication; pull its LHS out and rewrite the resulting forall */
		e0, e1 := r.Left(), r.Right()

		newCond := NewAnd(cond, e0, cond.Pos(), MakeInfoPair.Apply(cond.Info(), e0.Info()), NoTrafos)

		newForall := attachMetaDefault(
			vars,
			triggers,
			NewImplies(newCond, e1, rhs.Pos(), rhs.Info(), NoTrafos)) // TODO: this positional/info choice seems surprising. See also issue #249

		return o.DoDesugarSourceQuantifiedPermissionSyntax(newForall)

	case *CondExp:
		/* RHS is a conditional assertion; pull its condition out and rewrite the resulting foralls */
		b, e0, e1 := r.Cond(), r.Thn(), r.Els()

		newCond0 := NewAnd(cond, b, cond.Pos(), MakeInfoPair.Apply(cond.Info(), b.Info()), NoTrafos)
		newCond1 := NewAnd(cond, NewNot(b, b.Pos(), b.Info(), NoTrafos), cond.Pos(), MakeInfoPair.Apply(cond.Info(), b.Info()), NoTrafos)

		newForalls0 := o.DoDesugarSourceQuantifiedPermissionSyntax(attachMetaDefault(
			vars,
			triggers,
			NewImplies(newCond0, e0, rhs.Pos(), rhs.Info(), NoTrafos))) // TODO: this positional/info choice seems surprising. See also issue #249

		newForalls1 := o.DoDesugarSourceQuantifiedPermissionSyntax(attachMetaDefault(
			vars,
			triggers,
			NewImplies(newCond1, e1, rhs.Pos(), rhs.Info(), NoTrafos))) // TODO: this positional/info choice seems surprising. See also issue #249

		return rt.Concat(newForalls0, newForalls1)

	case *Forall: // no need to check nestedRhs is pure, or else consistency check should already have failed (e.h. impure lhs of implication)
		/* Source forall denotes a quantified permission assertion that potentially
		 * needs to be desugared
		 */
		nested := r
		nestedImplies := SourceQuantifiedPermissionAssertion.Unapply(nested).Get().F2
		nestedCond, nestedRhs := nestedImplies.Left(), nestedImplies.Right()
		nestedVars := nested.Variables()
		nestedTriggers := nested.Triggers()
		if len(nestedTriggers) == 0 {
			withTriggers := nested.AutoTrigger()
			nestedTriggers = withTriggers.Triggers()
		}

		// cross product
		combinedTriggers := rt.FlatMap(triggers, func(t *Trigger) []*Trigger {
			return rt.Map1(nestedTriggers, func(s *Trigger) *Trigger {
				return NewTrigger(rt.Concat(t.Exps(), s.Exps()), t.Pos(), MakeInfoPair.Apply(t.Info(), s.Info()), MakeTrafoPair.Apply(t.ErrT(), s.ErrT()))
			})
		})

		newCond := NewAnd(cond, nestedCond, cond.Pos(), MakeInfoPair.Apply(cond.Info(), nestedCond.Info()), NoTrafos)

		return o.DoDesugarSourceQuantifiedPermissionSyntax(attachMeta(rt.Concat(vars, nestedVars), combinedTriggers, NewImplies(newCond, nestedRhs, rhs.Pos(), rhs.Info(), rhs.ErrT()), source.Pos(), MakeInfoPair.Apply(source.Info(), nested.Info()), MakeTrafoPair.Apply(source.ErrT(), nested.ErrT())))

	case *Let:
		lt, v, e, bod := r, r.Variable(), r.Exp(), r.Body()
		forallWithoutLet := NewForall(vars, triggers, bod, source.Pos(), source.Info(), NoTrafos)
		// desugar the let-body
		desugaredWithoutLet := o.DoDesugarSourceQuantifiedPermissionSyntax(forallWithoutLet)
		return rt.Map1(desugaredWithoutLet, func(f *Forall) *Forall {
			if m, ok := SourceQuantifiedPermissionAssertion.Unapply(f).Unpack(); ok && !m.F2.Right().IsPure() {
				iqp, icond, irhs := m.F1, m.F2.Left(), m.F2.Right()
				// Since the rhs cannot be a let-binding, we expand the let-expression in it.
				// However, we still use a let in the condition; this preserves well-definedness if v isn't used anywhere
				return attachMeta(iqp.Variables(),
					rt.Map1(iqp.Triggers(), func(t *Trigger) *Trigger { return rt.As[*Trigger](t.Replace(v.LocalVar(), e)) }),
					NewImplies(
						NewAnd(cond, NewLet(v, e, icond, lt.Pos(), lt.Info(), lt.ErrT()), lt.Pos(), lt.Info(), lt.ErrT()),
						rt.As[Exp](irhs.Replace(v.LocalVar(), e)),
						iqp.Pos(), iqp.Info(), iqp.ErrT()),
					iqp.Pos(), iqp.Info(), iqp.ErrT())
			}
			if implies, ok := f.Exp().(*Implies); ok {
				iforall, icond, ibod := f, implies.Left(), implies.Right()
				// For all pure parts of the quantifier, we just re-wrap the body into a let.
				return attachMeta(iforall.Variables(), iforall.Triggers(),
					NewImplies(cond,
						NewLet(v, e, NewImplies(icond, ibod, lt.Pos(), lt.Info(), NoTrafos), lt.Pos(), lt.Info(), lt.ErrT()),
						lt.Pos(), lt.Info(), lt.ErrT()),
					iforall.Pos(), iforall.Info(), NoTrafos)
			}
			panic(rt.NewMatchError(f))
		})

	default:
		/* RHS does not need to be desugared (any further) */
		return []*Forall{source}
	}
}
