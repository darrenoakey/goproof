package smt

import (
	"math/big"
	"slices"

	"github.com/darrenoakey/goproof/solver/logic"
)

// maxDegree bounds the products which replacing equals by equals may create.
// Beyond it a candidate is still refuted by the bounds in tangent.
const maxDegree = 4

// split writes a product as its first factor times the others.
func (e *engine) split(m *logic.Term) (x, y *logic.Term) {
	return m.Args()[0], e.product(m.Args()[1:])
}

func (e *engine) product(xs []*logic.Term) *logic.Term {
	p := xs[0]
	for _, x := range xs[1:] {
		p = e.b.Mul(p, x)
	}
	return p
}

func (e *engine) numeral(s *logic.Sort, r *big.Rat) *logic.Term {
	if s.Kind() == logic.KindInt {
		return e.b.BigInt(r.Num())
	}
	return e.b.Rat(r)
}

// defineQuotient states what division means for a divisor other than zero.
func (e *engine) defineQuotient(t, x, y *logic.Term) error {
	b := e.b
	zero := e.numeral(y.Sort(), new(big.Rat))
	none := b.Eq(y, zero)
	switch t.Op() {
	case logic.OpRatDiv:
		return e.assert(b.Or(none, b.Eq(b.Mul(t, y), x)))
	case logic.OpTruncMod:
		return e.assert(b.Or(none, b.Eq(t, b.Sub(x, b.Mul(b.TruncDiv(x, y), y)))))
	}
	// The remainder has the sign of x, and is smaller than y in magnitude.
	r := b.Sub(x, b.Mul(t, y))
	up, down := b.Lt(zero, y), b.Lt(y, zero)
	return e.assertAll(
		b.Or(none, b.Lt(x, zero), b.And(b.Le(zero, r), b.Implies(up, b.Lt(r, y)), b.Implies(down, b.Lt(r, b.Neg(y))))),
		b.Or(none, b.Lt(zero, x), b.And(b.Le(r, zero), b.Implies(up, b.Lt(b.Neg(y), r)), b.Implies(down, b.Lt(y, r)))))
}

// products refutes a candidate which gives a product another value than its
// factors have. It adds, for each wrong product, the first of these that is
// new: facts about signs and units, equal factors replaced by each other, and
// bounds which exclude the present values.
func (e *engine) products() error {
	for _, m := range e.old() {
		if m.Op() != logic.OpMul {
			continue
		}
		x, y := e.split(m)
		if !e.has(y) {
			if err := e.register(y); err != nil { // its value is not known yet
				return err
			}
			continue
		}
		a, c := e.number(x), e.number(y)
		if e.number(m).Cmp(new(big.Rat).Mul(a, c)) == 0 {
			continue
		}
		for _, step := range []func() error{
			func() error { return e.units(m, x, y) },
			func() error { return e.replaceFactors(m) },
			func() error { return e.tangent(m, x, y, a, c) },
		} {
			before := len(e.known)
			if err := step(); err != nil {
				return err
			}
			if len(e.known) > before {
				break
			}
		}
	}
	return nil
}

// units relates m = x*y to zero and to its factors.
func (e *engine) units(m, x, y *logic.Term) error {
	b := e.b
	zero, one := new(big.Rat), big.NewRat(1, 1)
	z := e.numeral(m.Sort(), zero)
	if err := e.assert(b.Iff(b.Eq(m, z), b.Or(b.Eq(x, z), b.Eq(y, z)))); err != nil {
		return err
	}
	if x == y {
		if err := e.assert(b.Le(z, m)); err != nil {
			return err
		}
		if m.Sort().Kind() == logic.KindInt {
			if err := e.assertAll(b.Le(x, m), b.Le(b.Neg(x), m)); err != nil {
				return err
			}
		}
	}
	for _, at := range [][2]*big.Rat{{zero, zero}, {one, zero}, {zero, one}} {
		if err := e.tangent(m, x, y, at[0], at[1]); err != nil {
			return err
		}
	}
	return nil
}

// tangent states the sign of (x-a)*(y-c) = m - c*x - a*y + a*c on each side of
// a and c. Where x is a or y is c, that leaves m only its right value.
func (e *engine) tangent(m, x, y *logic.Term, a, c *big.Rat) error {
	b, s := e.b, m.Sort()
	p, q := e.numeral(s, a), e.numeral(s, c)
	line := b.Sub(b.Add(b.Scale(c, x), b.Scale(a, y)), e.numeral(s, new(big.Rat).Mul(a, c)))
	return e.assertAll(
		b.Or(b.Lt(x, p), b.Lt(y, q), b.Le(line, m)),
		b.Or(b.Lt(p, x), b.Lt(q, y), b.Le(line, m)),
		b.Or(b.Lt(x, p), b.Lt(q, y), b.Le(m, line)),
		b.Or(b.Lt(p, x), b.Lt(y, q), b.Le(m, line)))
}

func degree(t *logic.Term) int {
	switch t.Op() {
	case logic.OpNum:
		return 0
	case logic.OpLin, logic.OpMul, logic.OpToRat:
		d := 0
		for _, a := range t.Args() {
			if t.Op() == logic.OpMul {
				d += degree(a)
			} else {
				d = max(d, degree(a))
			}
		}
		return d
	}
	return 1
}

// replaceFactors rewrites m by equalities of the candidate: those it asserts,
// solved for a factor, and those between two factors which its values suggest,
// also when they differ by 1, as a counter and its bound do after a loop.
func (e *engine) replaceFactors(m *logic.Term) error {
	b := e.b
	for i, x := range m.Args() {
		if slices.Index(m.Args(), x) != i {
			continue
		}
		rest := e.product(slices.Delete(slices.Clone(m.Args()), i, i+1))
		by := func(premise, value *logic.Term) error {
			if premise == b.False() {
				return nil
			}
			n := b.Mul(value, rest)
			if degree(n) > maxDegree {
				return nil
			}
			return e.assert(b.Implies(premise, b.Eq(m, n)))
		}
		seen := map[*logic.Term]bool{x: true}
		for _, t := range e.old() {
			switch {
			case t.Op() == logic.OpEq && t.Args()[0].Sort().Equal(x.Sort()) && e.truth(t):
				d := b.Sub(t.Args()[0], t.Args()[1]) // is 0
				k := big.NewRat(1, 1)
				if d.Op() == logic.OpLin {
					j := slices.Index(d.Args(), x)
					if j < 0 {
						continue
					}
					k = d.Coefs()[j]
				} else if d != x {
					continue
				}
				inverse := new(big.Rat).Inv(k)
				if x.Sort().Kind() == logic.KindInt && !inverse.IsInt() {
					continue
				}
				if err := by(t, b.Sub(x, b.Scale(inverse, d))); err != nil {
					return err
				}
			case t.Op() == logic.OpMul && t.Sort().Equal(x.Sort()):
				for _, u := range t.Args() {
					if seen[u] {
						continue
					}
					seen[u] = true
					gap := new(big.Rat).Sub(e.number(x), e.number(u))
					if new(big.Rat).Abs(gap).Cmp(big.NewRat(1, 1)) > 0 || !gap.IsInt() {
						continue
					}
					value := b.Add(u, e.numeral(x.Sort(), gap))
					if err := by(b.Eq(x, value), value); err != nil {
						return err
					}
				}
			}
		}
	}
	return nil
}
