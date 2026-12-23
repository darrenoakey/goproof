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
		n = b.requantify(t, func(x *Term) *Term { return b.replace(x, inner, fresh) })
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

// requantify applies f to the body and the triggers of a quantifier. A pattern
// that f simplifies to something else goes, and with it a group that no longer
// mentions every variable. That can only lose instances.
func (b *Builder) requantify(q *Term, f func(*Term) *Term) *Term {
	var groups [][]*Term
	for _, g := range q.triggers {
		var kept []*Term
		for _, p := range g {
			if p = f(p); IsPattern(p) {
				kept = append(kept, p)
			}
		}
		if Covers(q.vars, kept) {
			groups = append(groups, kept)
		}
	}
	return b.Forall(q.vars, groups, f(q.args[0]))
}

// IsPattern reports whether a term may stand in a trigger: an application or an
// operation of a collection, option, dictionary or array.
func IsPattern(t *Term) bool { return t.op == OpApp || t.op >= OpSeqLit }

// Covers reports whether the patterns together mention every variable.
func Covers(vars, patterns []*Term) bool {
	for _, v := range vars {
		if !slices.ContainsFunc(patterns, func(p *Term) bool { return slices.Contains(p.free, v) }) {
			return false
		}
	}
	return true
}

// Abstract replaces constants everywhere in t, also under quantifiers and in
// triggers. The replacements may be bound variables, which a caller then
// quantifies over: that is how a term that was built with constants becomes the
// body of a quantifier. A variable that a quantifier within t would capture is an
// error of the builder.
func (b *Builder) Abstract(t *Term, by map[*Term]*Term) *Term {
	if !b.usable(t) {
		return b.bad
	}
	var free []*Term
	for c, x := range by {
		if !b.usable(c, x) {
			return b.bad
		}
		if c.op != OpConst || !x.sort.Equal(c.sort) {
			return b.fail("cannot abstract %s to %s", c, x)
		}
		free = append(free, x.free...)
	}
	memo := make(map[*Term]*Term)
	var walk func(t *Term) *Term
	walk = func(t *Term) *Term {
		if x := by[t]; x != nil {
			return x
		}
		if n := memo[t]; n != nil {
			return n
		}
		n := t
		switch {
		case t.op == OpForall:
			if v := slices.IndexFunc(t.vars, func(v *Term) bool { return slices.Contains(free, v) }); v >= 0 {
				return b.fail("%s would be captured", t.vars[v])
			}
			n = b.requantify(t, walk)
		case len(t.args) > 0:
			xs := make([]*Term, len(t.args))
			for i, a := range t.args {
				xs[i] = walk(a)
			}
			if !slices.Equal(xs, t.args) {
				n = b.rebuild(t, xs)
			}
		}
		memo[t] = n
		return n
	}
	return walk(t)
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
	case OpData:
		return b.Construct(t.sort, t.con, xs...)
	case OpIs:
		return b.Is(xs[0], t.con)
	case OpField:
		for _, c := range xs[0].sort.Constructors() {
			if c.Name == t.con && t.part < len(c.Fields) {
				return b.Field(xs[0], t.con, c.Fields[t.part].Name)
			}
		}
		return b.fail("%s lost its constructor", t)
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
