package logic

import "slices"

// True is the true proposition.
func (b *Builder) True() *Term { return b.yes }

// False is the false proposition.
func (b *Builder) False() *Term { return b.no }

// Bool is the proposition with that truth value.
func (b *Builder) Bool(v bool) *Term {
	if v {
		return b.yes
	}
	return b.no
}

func (b *Builder) props(ts ...*Term) bool {
	if !b.usable(ts...) {
		return false
	}
	for _, t := range ts {
		if t.sort.kind != KindBool {
			b.fail("%s has sort %s, not Bool", t, t.sort)
			return false
		}
	}
	return true
}

// Not is negation.
func (b *Builder) Not(a *Term) *Term {
	if !b.props(a) {
		return b.bad
	}
	switch a.op {
	case OpTrue:
		return b.no
	case OpFalse:
		return b.yes
	case OpNot:
		return a.args[0]
	}
	return b.mk(Term{op: OpNot, sort: boolSort, args: []*Term{a}})
}

// And is conjunction, true when empty.
func (b *Builder) And(xs ...*Term) *Term { return b.junction(OpAnd, b.yes, b.no, xs) }

// Or is disjunction, false when empty.
func (b *Builder) Or(xs ...*Term) *Term { return b.junction(OpOr, b.no, b.yes, xs) }

func (b *Builder) junction(op Op, unit, zero *Term, xs []*Term) *Term {
	if !b.props(xs...) {
		return b.bad
	}
	var flat []*Term
	for _, x := range xs {
		if x.op == op {
			flat = append(flat, x.args...)
		} else if x != unit {
			flat = append(flat, x)
		}
	}
	slices.SortFunc(flat, byKey)
	flat = slices.Compact(flat)
	for _, x := range flat {
		if x == zero {
			return zero
		}
		if x.op == OpNot && slices.Contains(flat, x.args[0]) {
			return zero
		}
	}
	switch len(flat) {
	case 0:
		return unit
	case 1:
		return flat[0]
	}
	return b.mk(Term{op: op, sort: boolSort, args: flat})
}

// Implies is material implication.
func (b *Builder) Implies(a, c *Term) *Term { return b.Or(b.Not(a), c) }

// Iff is equivalence.
func (b *Builder) Iff(a, c *Term) *Term { return b.And(b.Implies(a, c), b.Implies(c, a)) }

// Ite selects one of two terms of the same sort.
func (b *Builder) Ite(c, x, y *Term) *Term {
	if !b.props(c) || !b.usable(x, y) {
		return b.bad
	}
	if !x.sort.Equal(y.sort) {
		return b.fail("branches have sorts %s and %s", x.sort, y.sort)
	}
	switch {
	case c == b.yes || x == y:
		return x
	case c == b.no:
		return y
	case x.sort.kind == KindBool:
		return b.And(b.Implies(c, x), b.Or(c, y))
	}
	return b.mk(Term{op: OpIte, sort: x.sort, args: []*Term{c, x, y}})
}

// Eq is equality. On collections it is extensional.
func (b *Builder) Eq(x, y *Term) *Term {
	if !b.usable(x, y) {
		return b.bad
	}
	if !x.sort.Equal(y.sort) {
		return b.fail("equality between sorts %s and %s", x.sort, y.sort)
	}
	if x == y {
		return b.yes
	}
	if x.sort.kind == KindBool {
		return b.Iff(x, y)
	}
	if x.sort.Numeric() {
		if v, known := b.apart(x, y); known {
			return b.Bool(v)
		}
	}
	if x.op == OpData && y.op == OpData {
		if x.con != y.con {
			return b.no
		}
		parts := make([]*Term, len(x.args))
		for i := range parts {
			parts[i] = b.Eq(x.args[i], y.args[i])
		}
		return b.And(parts...)
	}
	if y.key < x.key {
		x, y = y, x
	}
	return b.mk(Term{op: OpEq, sort: boolSort, args: []*Term{x, y}})
}

// Distinct says that no two of the terms are equal.
func (b *Builder) Distinct(xs ...*Term) *Term {
	if !b.usable(xs...) {
		return b.bad
	}
	var out []*Term
	for i, x := range xs {
		for _, y := range xs[:i] {
			out = append(out, b.Not(b.Eq(x, y)))
		}
	}
	return b.And(out...)
}

// Forall quantifies over all values of vars. Every group of triggers must
// mention every variable.
func (b *Builder) Forall(vars []*Term, triggers [][]*Term, body *Term) *Term {
	if !b.usable(vars...) || !b.props(body) {
		return b.bad
	}
	if len(vars) == 0 {
		return body
	}
	for i, v := range vars {
		if v.op != OpVar || slices.Contains(vars[:i], v) {
			return b.fail("%s is not a distinct bound variable", v)
		}
	}
	groups := make([][]*Term, 0, len(triggers))
	for _, g := range triggers {
		if !b.usable(g...) {
			return b.bad
		}
		if !Covers(vars, g) {
			return b.fail("a trigger does not mention every variable")
		}
		for _, p := range g {
			if !IsPattern(p) {
				return b.fail("%s cannot be a trigger", p)
			}
		}
		groups = append(groups, slices.Clone(g))
	}
	if body == b.yes || body == b.no {
		return body // every sort is non-empty
	}
	return b.mk(Term{op: OpForall, sort: boolSort, args: []*Term{body}, vars: slices.Clone(vars), triggers: groups})
}

// Exists is the dual of Forall.
func (b *Builder) Exists(vars []*Term, triggers [][]*Term, body *Term) *Term {
	return b.Not(b.Forall(vars, triggers, b.Not(body)))
}
