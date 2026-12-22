package logic

import (
	"math/big"
	"slices"
)

// Replace substitutes closed terms for free bound variables. A quantifier
// inside t that binds the same variable keeps it.
func (b *Builder) Replace(t *Term, by map[*Term]*Term) *Term {
	if !b.usable(t) {
		return b.bad
	}
	for v, x := range by {
		if !b.usable(v, x) {
			return b.bad
		}
		if v.op != OpVar || !x.Closed() || !x.sort.Equal(v.sort) {
			return b.fail("cannot replace %s by %s", v, x)
		}
	}
	return b.replace(t, by, make(map[*Term]*Term))
}

func (b *Builder) replace(t *Term, by, memo map[*Term]*Term) *Term {
	if !slices.ContainsFunc(t.free, func(v *Term) bool { return by[v] != nil }) {
		return t
	}
	if t.op == OpVar {
		return by[t]
	}
	if n := memo[t]; n != nil {
		return n
	}
	var n *Term
	if t.op == OpForall {
		inner := make(map[*Term]*Term, len(by))
		for v, x := range by {
			if !slices.Contains(t.vars, v) {
				inner[v] = x
			}
		}
		fresh := make(map[*Term]*Term)
		groups := make([][]*Term, len(t.triggers))
		for i, g := range t.triggers {
			for _, p := range g {
				groups[i] = append(groups[i], b.replace(p, inner, fresh))
			}
		}
		n = b.Forall(t.vars, groups, b.replace(t.args[0], inner, fresh))
	} else {
		xs := make([]*Term, len(t.args))
		for i, a := range t.args {
			xs[i] = b.replace(a, by, memo)
		}
		n = b.rebuild(t, xs)
	}
	memo[t] = n
	return n
}

// rebuild applies the operation of t to other operands of the same sorts,
// through the constructors, so that the result is in canonical form.
func (b *Builder) rebuild(t *Term, xs []*Term) *Term {
	switch t.op {
	case OpApp:
		return b.Apply(t.fn, xs...)
	case OpNot:
		return b.Not(xs[0])
	case OpAnd:
		return b.And(xs...)
	case OpOr:
		return b.Or(xs...)
	case OpIte:
		return b.Ite(xs[0], xs[1], xs[2])
	case OpEq:
		return b.Eq(xs[0], xs[1])
	case OpLin:
		l := newLinear()
		l.k.Set(t.num)
		for i, x := range xs {
			l.add(t.coef[i], x)
		}
		return b.sum(l, t.sort)
	case OpMul:
		p := xs[0]
		for _, x := range xs[1:] {
			p = b.Mul(p, x)
		}
		return p
	case OpTruncDiv, OpTruncMod, OpRatDiv:
		return b.divide(t.op, t.sort, xs[0], xs[1])
	case OpToRat:
		return b.ToRat(xs[0])
	case OpLe, OpLt:
		l := newLinear()
		l.add(big.NewRat(1, 1), xs[0])
		return b.compare(l, xs[0].sort, t.op == OpLt)
	case OpSome:
		return b.Some(xs[0])
	case OpIsSome:
		return b.IsSome(xs[0])
	case OpGet:
		return b.Get(xs[0])
	}
	// The remaining constructors only check sorts, which have not changed.
	return b.node(t.op, t.sort, xs...)
}
