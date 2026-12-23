package smt

import (
	"math/big"
	"slices"

	"github.com/darrenoakey/goproof/solver/logic"
)

// refuteForall says that a quantifier is true or its body is false for some
// values, which it names.
func (e *engine) refuteForall(q *logic.Term) *logic.Term {
	by := make(map[*logic.Term]*logic.Term)
	names := make([]*logic.Term, len(q.Bound()))
	for i, v := range q.Bound() {
		names[i] = e.b.Fresh(v.Name(), v.Sort())
		by[v] = names[i]
	}
	e.refuters[q] = names
	return e.b.Not(e.b.Replace(q.Args()[0], by))
}

// instantiate adds, for every true quantifier, the instances that its
// triggers find among the terms of the candidate and that the candidate does
// not already satisfy. Every instance is valid, so
// inexact matching can only miss some or add useless ones.
func (e *engine) instantiate() error {
	for _, q := range e.old() {
		if q.Op() != logic.OpForall || !e.truth(q) {
			continue
		}
		for _, group := range e.triggersOf(q) {
			found := []map[*logic.Term]*logic.Term{{}}
			for _, p := range group {
				var next []map[*logic.Term]*logic.Term
				for _, by := range found {
					for _, g := range e.old() {
						if err := e.ctx.Err(); err != nil {
							return err
						}
						next = append(next, e.matchTerm(p, g, by)...)
						if len(next) > e.lim.Instances {
							return overLimit("Instances")
						}
					}
				}
				found = next
			}
			var full []map[*logic.Term]*logic.Term
			for _, by := range found {
				full = append(full, e.complete(q, by)...)
				if len(full) > e.lim.Instances {
					return overLimit("Instances")
				}
			}
			for _, by := range full {
				body := e.b.Replace(q.Args()[0], by)
				lemma := e.b.Or(e.b.Not(q), body)
				if e.known[lemma] || e.satisfied(body) {
					continue
				}
				if e.instances >= e.lim.Instances {
					return overLimit("Instances")
				}
				e.instances++
				if err := e.assert(lemma); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// match extends by in every way that makes pattern p equal to some member of
// the class of g.
func (e *engine) match(p, g *logic.Term, by map[*logic.Term]*logic.Term) []map[*logic.Term]*logic.Term {
	if !p.Sort().Equal(g.Sort()) {
		return nil
	}
	if p = e.b.Replace(p, by); p.Closed() {
		if e.equal(p, g) {
			return []map[*logic.Term]*logic.Term{by}
		}
		return nil
	}
	switch p.Op() {
	case logic.OpMul:
		// Two factors may stand in either order.
		if len(p.Args()) == 2 {
			var out []map[*logic.Term]*logic.Term
			for _, m := range e.members(g) {
				if m.Op() != logic.OpMul || len(m.Args()) != 2 {
					continue
				}
				for i := range 2 {
					for _, by := range e.match(p.Args()[0], m.Args()[i], by) {
						out = append(out, e.match(p.Args()[1], m.Args()[1-i], by)...)
					}
				}
			}
			return out
		}
	case logic.OpVar:
		return []map[*logic.Term]*logic.Term{extend(by, p, g)}
	case logic.OpLin:
		return e.matchSum(p, g, by)
	}
	var out []map[*logic.Term]*logic.Term
	for _, m := range e.members(g) {
		out = append(out, e.matchTerm(p, m, by)...)
	}
	return out
}

// matchTerm matches an application against exactly g. A quantifier matches
// nothing: its body would bind variables to open terms.
func (e *engine) matchTerm(p, g *logic.Term, by map[*logic.Term]*logic.Term) []map[*logic.Term]*logic.Term {
	if p.Op() == logic.OpForall || p.Op() != g.Op() || p.Name() != g.Name() || !p.Sort().Equal(g.Sort()) || len(p.Args()) != len(g.Args()) {
		return nil
	}
	found := []map[*logic.Term]*logic.Term{by}
	for i, a := range p.Args() {
		var next []map[*logic.Term]*logic.Term
		for _, by := range found {
			next = append(next, e.match(a, g.Args()[i], by)...)
		}
		found = next
	}
	return found
}

func extend(by map[*logic.Term]*logic.Term, v, x *logic.Term) map[*logic.Term]*logic.Term {
	out := map[*logic.Term]*logic.Term{v: x}
	for k, y := range by {
		out[k] = y
	}
	return out
}

// matchSum solves p = g for the only variable in the sum p, if its factor is
// 1 or -1.
func (e *engine) matchSum(p, g *logic.Term, by map[*logic.Term]*logic.Term) []map[*logic.Term]*logic.Term {
	k := slices.IndexFunc(p.Args(), func(a *logic.Term) bool { return a.Op() == logic.OpVar })
	if k < 0 || len(p.Free()) != 1 {
		return nil
	}
	v, f := p.Args()[k], p.Coefs()[k]
	if new(big.Rat).Abs(f).Cmp(big.NewRat(1, 1)) != 0 {
		return nil
	}
	zero := e.b.Replace(p, map[*logic.Term]*logic.Term{v: e.b.Sub(g, g)})
	x := e.b.Scale(f, e.b.Sub(g, zero)) // f is its own inverse
	return []map[*logic.Term]*logic.Term{extend(by, v, x)}
}

// equal reports whether the candidate makes two closed terms equal.
func (e *engine) equal(p, g *logic.Term) bool {
	if p.Sort().Numeric() && p.Sort().Equal(g.Sort()) {
		return e.number(p).Cmp(e.number(g)) == 0
	}
	return e.has(p) && e.class(p) == e.class(g)
}

// parts registers the closed terms within the triggers of a quantifier, so
// that patterns can be compared with them.
func (e *engine) parts(q *logic.Term) error {
	var walk func(t *logic.Term) error
	walk = func(t *logic.Term) error {
		if t.Closed() {
			return e.register(t)
		}
		for _, a := range t.Args() {
			if err := walk(a); err != nil {
				return err
			}
		}
		return nil
	}
	for _, group := range e.triggersOf(q) {
		for _, p := range group {
			if err := walk(p); err != nil {
				return err
			}
		}
	}
	return nil
}

// correct adds the instances of true quantifiers that a model violates, and
// reports whether there were any. Each instance is valid like that of a trigger.
func (e *engine) correct(m *logic.Model) (more bool, err error) {
	for _, q := range e.old() {
		if q.Op() != logic.OpForall || !e.truth(q) {
			continue
		}
		values, err := m.Failing(q)
		if err != nil || len(values) != len(q.Bound()) {
			continue // true, or not to be told
		}
		by := make(map[*logic.Term]*logic.Term, len(values))
		for i, v := range q.Bound() {
			if x := e.literalOf(values[i]); x != nil {
				by[v] = x
			}
		}
		if len(by) != len(values) {
			continue
		}
		lemma := e.b.Or(e.b.Not(q), e.b.Replace(q.Args()[0], by))
		if e.known[lemma] {
			continue
		}
		if e.instances >= e.lim.Instances {
			return false, overLimit("Instances")
		}
		e.instances++
		if err := e.assert(lemma); err != nil {
			return false, err
		}
		more = true
	}
	return more, nil
}

// literalOf is the closed term of a Boolean or a number, or nil.
func (e *engine) literalOf(v logic.Value) *logic.Term {
	if t, ok := v.Bool(); ok {
		return e.b.Bool(t)
	}
	if n, ok := v.Int(); ok {
		return e.b.BigInt(n)
	}
	if r, ok := v.Rat(); ok {
		return e.b.Rat(r)
	}
	return nil
}
