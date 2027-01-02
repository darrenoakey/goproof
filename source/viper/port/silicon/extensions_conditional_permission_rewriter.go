// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Silicon src/main/scala/extensions/ConditionalPermissionRewriter.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// conditionalPermissionRewriterContext is the ContextC[Node, Condition] of the rewriter strategy.
type conditionalPermissionRewriterContext = *silver.ContextC[silver.Node, *Condition]

/** An AST rewriter that transforms accessibility predicates under conditionals into accessibility
 * predicates with corresponding conditional permission expressions. E.g. it transforms
 *   b ==> acc(x.f, p)
 * to
 *   acc(x.f, b ? p : none)
 *
 */
type ConditionalPermissionRewriter struct {
	ternaryRewriter silver.Strategy[silver.Node, silver.SimpleContext[silver.Node]]
}

func NewConditionalPermissionRewriter() *ConditionalPermissionRewriter {
	return &ConditionalPermissionRewriter{ternaryRewriter: newConditionalPermissionRewriterTernaryRewriter()}
}

// rewriter is `private def rewriter(implicit p: Program, allowCondWildcard: Boolean,
// alreadySeen: mutable.HashSet[Exp]) = ViperStrategy.Context[Condition]({...}, Condition(), Traverse.TopDown).recurseFunc({...})`.
func (x *ConditionalPermissionRewriter) rewriter(p *silver.Program, allowCondWildcard bool, alreadySeen *rt.MutSet[silver.Exp]) silver.Strategy[silver.Node, conditionalPermissionRewriterContext] {
	type result = rt.Tuple2[silver.Node, conditionalPermissionRewriterContext]
	noProofObligations := func(e silver.Exp) bool { return len(silver.Expressions.ProofObligations(e)(p)) == 0 }
	return silver.ViperStrategyObj.Context(func(nc result) (result, bool) {
		n, cc := nc.F1, nc.F2
		// Does NOT rewrite ternary expressions; those have to be transformed to implications in advance
		// using the ternaryRewriter below.
		//
		// General note regarding the AST transformer framework: the new node, i.e. the node returned in
		// a match case, will not itself be visited again. The recurseFunc, defined below, will determine
		// which of the new node's children will be visited.

		// case (i@Implies(cond, acc: AccessPredicate), cc) =>
		if i, ok := n.(*silver.Implies); ok {
			if acc, ok := i.Right().(silver.AccessPredicate); ok {
				cond := i.Left()
				// Found an implication b ==> acc(...)
				// Transformation causes issues if the permission involve a wildcard, so we avoid that case.
				// Also, we cannot push perm and forperm expressions further in, since their value may be different at different
				// places in the same assertion.
				var res silver.Exp
				if (allowCondWildcard || !silver.Node_Contains2[*silver.WildcardPerm](acc.Perm())) && !silver.Expressions.ContainsPermissionIntrospection(cond) {
					res = x.conditionalize(acc, cc.C().AndTimesAnd(cond), allowCondWildcard, p) // Won't recurse into acc's children (see recurseFunc below)
				} else {
					res = silver.NewImplies(silver.NewAnd(cc.C().Exp(), cond, silver.NoPosition, silver.NoInfo, silver.NoTrafos), acc, i.Pos(), i.Info(), i.ErrT())
				}
				alreadySeen.Add(res)
				return rt.T2[silver.Node](res, cc), true
			}
		}

		// case (i@Implies(cond, l: Let), cc) if !l.isPure =>
		if i, ok := n.(*silver.Implies); ok {
			if l, ok := i.Right().(*silver.Let); ok && !l.IsPure() {
				cond := i.Left()
				if noProofObligations(l.Exp()) && !silver.Expressions.ContainsPermissionIntrospection(cond) {
					return rt.T2[silver.Node](l, cc.UpdateContext(cc.C().AndTimesAnd(cond))), true
				}
				// bound expression might only be well-defined under context condition;
				// thus, don't push conditions further in.
				res := silver.NewImplies(silver.NewAnd(cc.C().Exp(), cond, silver.NoPosition, silver.NoInfo, silver.NoTrafos), l, i.Pos(), i.Info(), i.ErrT())
				alreadySeen.Add(res)
				return rt.T2[silver.Node](res, cc), true
			}
		}

		// case (impl: Implies, cc) if !impl.right.isPure =>
		if impl, ok := n.(*silver.Implies); ok && !impl.Right().IsPure() {
			// Entering an implication b ==> A, where A is not pure, i.e. contains an accessibility accessibility
			if silver.Expressions.ContainsPermissionIntrospection(impl.Left()) {
				return rt.T2[silver.Node](silver.NewImplies(silver.NewAnd(cc.C().Exp(), impl.Left(), silver.NoPosition, silver.NoInfo, silver.NoTrafos), impl.Right(),
					impl.Pos(), impl.Info(), impl.ErrT()), cc), true
			}
			return rt.T2[silver.Node](impl.Right(), cc.UpdateContext(cc.C().AndTimesAnd(impl.Left()))), true
		}

		// case (acc: AccessPredicate, cc) if cc.c.optExp.nonEmpty =>
		if acc, ok := n.(silver.AccessPredicate); ok && cc.C().OptExp().NonEmpty() {
			// Found an accessibility predicate nested under some conditionals
			// Wildcards may cause issues, see above.
			var res silver.Exp
			if allowCondWildcard || !silver.Node_Contains2[*silver.WildcardPerm](acc.Perm()) {
				res = x.conditionalize(acc, cc.C(), allowCondWildcard, p) // Won't recurse into acc's children
			} else {
				res = silver.NewImplies(cc.C().Exp(), acc, acc.Pos(), acc.Info(), acc.ErrT())
			}
			alreadySeen.Add(res)
			return rt.T2[silver.Node](res, cc), true
		}

		// case (l: Let, cc) if Expressions.proofObligations(l.exp)(p).nonEmpty =>
		if l, ok := n.(*silver.Let); ok && !noProofObligations(l.Exp()) {
			// Bound expression might only be well-defined under context conditions;
			// thus, don't push conditions further in.
			res := silver.NewImplies(cc.C().Exp(), l, l.Pos(), l.Info(), l.ErrT())
			alreadySeen.Add(res)
			return rt.T2[silver.Node](res, cc), true
		}

		// case (exp: Exp, cc) if cc.c.optExp.nonEmpty && exp.isPure =>
		if exp, ok := n.(silver.Exp); ok && cc.C().OptExp().NonEmpty() && exp.IsPure() {
			// Found a pure expression nested under some conditionals
			cond := cc.C().Exp()
			return rt.T2[silver.Node](silver.NewImplies(cond, exp, cond.Pos(), cond.Info(), cond.ErrT()), cc), true // Won't recurse into exp's children
		}

		return nc, false
	}, NewCondition(rt.None[silver.Exp]()), silver.Traverse.TopDown()).RecurseFunc(func(n silver.Node) ([]any, bool) {
		if e, ok := n.(silver.Exp); ok && alreadySeen.Contains(e) {
			return nil, true
		}
		if exp, ok := n.(silver.Exp); ok && exp.IsPure() {
			return nil, true // Don't recurse into pure expressions
		}
		switch e := n.(type) {
		case silver.AccessPredicate:
			return nil, true // Don't recurse into accessibility predicates
		case *silver.Forall:
			return []any{e.Exp()}, true // Don't recurse into triggers
		case *silver.Exists:
			return []any{e.Exp()}, true // Don't recurse into triggers
		case *silver.Let:
			return []any{e.Body()}, true // Don't recurse into bound expression
		}
		return nil, false
	})
}

// newConditionalPermissionRewriterTernaryRewriter is the initialiser of `private val ternaryRewriter = ViperStrategy.Slim{...}`.
//
// Rewrite impure ternary expressions to a conjuction of implications in order to be able to use the implication
// rewriter above.
func newConditionalPermissionRewriterTernaryRewriter() silver.Strategy[silver.Node, silver.SimpleContext[silver.Node]] {
	return silver.ViperStrategyObj.Slim(func(n silver.Node) (silver.Node, bool) {
		if ce, ok := n.(*silver.CondExp); ok {
			cond, tExp, fExp := ce.Cond(), ce.Thn(), ce.Els()
			if (!tExp.IsPure() || !fExp.IsPure()) && !silver.Expressions.ContainsPermissionIntrospection(cond) {
				return silver.NewAnd(silver.NewImplies(cond, tExp, ce.Pos(), ce.Info(), ce.ErrT()),
					silver.NewImplies(silver.NewNot(cond, cond.Pos(), cond.Info(), cond.ErrT()), fExp, ce.Pos(), ce.Info(), ce.ErrT()),
					ce.Pos(), ce.Info(), ce.ErrT()), true
			}
		}
		return nil, false
	}, silver.Traverse.TopDown())
}

/** Conservatively transforms all conditional accessibility predicates in `root` into unconditional accessibility
 * predicates with suitable conditional permission expressions when this is safe to do.
 */
func (x *ConditionalPermissionRewriter) Rewrite(root *silver.Program, allowTernaryWildcardsInFunctions bool) *silver.Program {
	noTernaryProgram := rt.As[*silver.Program](x.ternaryRewriter.Execute(root))
	functionRewriter := x.rewriter(root, allowTernaryWildcardsInFunctions, rt.NewMutSet[silver.Exp]())
	nonFunctionRewriter := x.rewriter(root, false, rt.NewMutSet[silver.Exp]())
	functions := rt.Map1(noTernaryProgram.Functions(), func(f *silver.Function) *silver.Function {
		return rt.As[*silver.Function](functionRewriter.Execute(f))
	})
	predicates := rt.Map1(noTernaryProgram.Predicates(), func(p *silver.Predicate) *silver.Predicate {
		return rt.As[*silver.Predicate](nonFunctionRewriter.Execute(p))
	})
	methods := rt.Map1(noTernaryProgram.Methods(), func(m *silver.Method) *silver.Method {
		return rt.As[*silver.Method](nonFunctionRewriter.Execute(m))
	})
	res := silver.NewProgram(noTernaryProgram.Domains(), noTernaryProgram.Fields(), functions, predicates, methods, noTernaryProgram.Extensions(),
		noTernaryProgram.Pos(), noTernaryProgram.Info(), noTernaryProgram.ErrT())
	return res
}

/** Convenient factory for a node CondExp(cond, perm). */
// The Scala default `elsePerm: Exp = NoPerm()()` is passed explicitly by callers.
func (x *ConditionalPermissionRewriter) makeCondExp(cond silver.Exp, perm silver.Exp, elsePerm silver.Exp) *silver.CondExp {
	return silver.NewCondExp(cond, perm, elsePerm, perm.Pos(), perm.Info(), perm.ErrT())
}

/** Makes `acc`'s permissions conditional w.r.t. `cond`.
 */
func (x *ConditionalPermissionRewriter) conditionalize(acc silver.AccessPredicate, cond *Condition, isFunction bool, p *silver.Program) silver.Exp {
	// We have to be careful not to introduce well-definedness issues when conditionalizing.
	// For example, if we transform
	// i >= 0 && i < |s| ==> acc(s[i].f)
	// to
	// acc(s[i].f, i >= 0 && i < |s| ? write : none)
	// then backends may complain that s[i].f is not well-defined. Thus, we only perform the
	// transformation if receiver/argument expressions are always well-defined.
	var defaultPerm silver.Exp
	if isFunction {
		defaultPerm = silver.NewWildcardPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	} else {
		defaultPerm = silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	}
	// condPerm is `Some(makeCondExp(cond.exp, perm.getOrElse(defaultPerm)))`.
	condPerm := func(perm rt.Option[silver.Exp]) rt.Option[silver.Exp] {
		return rt.Some[silver.Exp](x.makeCondExp(cond.Exp(), perm.GetOrElse(func() silver.Exp { return defaultPerm }),
			silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)))
	}
	switch a := acc.(type) {
	case *silver.FieldAccessPredicate:
		loc := rt.As[*silver.FieldAccess](a.Loc())
		if len(silver.Expressions.ProofObligations(loc.Rcv())(p)) == 0 {
			return silver.NewFieldAccessPredicate(loc, condPerm(a.PermExp()), acc.Pos(), acc.Info(), acc.ErrT())
		}
		// Hack: use a conditional null as the receiver, that's always well-defined.
		fieldAccess := silver.NewFieldAccess(x.makeCondExp(cond.Exp(), loc.Rcv(), silver.NewNullLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)), loc.Field(),
			loc.Pos(), loc.Info(), loc.ErrT())
		return silver.NewFieldAccessPredicate(fieldAccess, condPerm(a.PermExp()), acc.Pos(), acc.Info(), acc.ErrT())
	case *silver.PredicateAccessPredicate:
		loc := rt.As[*silver.PredicateAccess](a.Loc())
		if !rt.Exists(loc.Args(), func(e silver.Exp) bool { return len(silver.Expressions.ProofObligations(e)(p)) != 0 }) {
			return silver.NewPredicateAccessPredicate(loc, condPerm(a.PermExp()), acc.Pos(), acc.Info(), acc.ErrT())
		}
		return silver.NewImplies(cond.Exp(), acc, acc.Pos(), acc.Info(), acc.ErrT())
	case *silver.MagicWand:
		// Since wands do not have permission amounts, we cannot conditionalize them;
		// in order to be able to support programs with wands at all, we just write an implication.
		return silver.NewImplies(cond.Exp(), a, acc.Pos(), acc.Info(), acc.ErrT())
	}
	panic(rt.NewMatchError(acc))
}

/** Class Condition represents a potentially vacuous (i.e. true) condition that can be strengthened
 * by adding another conjunct.
 *
 * @param optExp Optional condition, with `None` representing the vacuous condition `true`.
 */
type Condition struct {
	optExp rt.Option[silver.Exp]
}

// NewCondition is the constructor of Condition. The Scala default `optExp = None` is passed explicitly by callers.
func NewCondition(optExp rt.Option[silver.Exp]) *Condition { return &Condition{optExp: optExp} }

func (c *Condition) OptExp() rt.Option[silver.Exp] { return c.optExp }

/** Returns a new condition that represents the conjunction of this and the other expression.
 * If `this.optExp` is `None`, the returned condition will just be the other. E.g. `b1 &*& b2`
 * will yield `b1 && b2`, whereas `None &*& b2` will yields just `b2`.
 *
 * @param other The additional conjunct.
 * @return The logical conjunction of this and the other conjunct.
 */
func (c *Condition) AndTimesAnd(other silver.Exp) *Condition {
	var newExp silver.Exp
	if exp, ok := c.optExp.Unpack(); ok {
		newExp = silver.NewAnd(exp, other, other.Pos(), other.Info(), other.ErrT())
	} else {
		newExp = other
	}

	return NewCondition(rt.Some(newExp))
}

func (c *Condition) Exp() silver.Exp {
	return c.optExp.GetOrElse(func() silver.Exp {
		return silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})
}

func (*Condition) ProductPrefix() string    { return "Condition" }
func (c *Condition) ProductElements() []any { return []any{c.optExp} }
