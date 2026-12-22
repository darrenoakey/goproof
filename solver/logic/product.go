package logic

import (
	"math/big"
	"slices"
)

// maxExpanded bounds the number of term pairs that Mul multiplies out. A
// larger product is kept with its sums as factors, which loses no meaning.
const maxExpanded = 1024

// Mul is the product of two numbers of one sort. Sums are multiplied out, so
// two polynomials which are identical as such give the same term.
func (b *Builder) Mul(x, y *Term) *Term {
	if !b.numbers(x, y) {
		return b.bad
	}
	p, q := newLinear(), newLinear()
	p.add(big.NewRat(1, 1), x)
	q.add(big.NewRat(1, 1), y)
	ps, qs := p.leaves(), q.leaves()
	if len(ps) > 0 && len(qs) > 0 && (len(ps)+1)*(len(qs)+1) > maxExpanded {
		return b.monomial(x.sort, factors(x), factors(y))
	}
	out := newLinear()
	out.k.Mul(p.k, q.k)
	for _, s := range ps {
		out.add(new(big.Rat).Mul(p.coef[s], q.k), s)
		for _, t := range qs {
			out.add(new(big.Rat).Mul(p.coef[s], q.coef[t]), b.monomial(x.sort, factors(s), factors(t)))
		}
	}
	for _, t := range qs {
		out.add(new(big.Rat).Mul(p.k, q.coef[t]), t)
	}
	return b.sum(out, x.sort)
}

// factors lists the factors of a leaf. The embedding of an integer product is
// the product of the embedded factors, all of which are leaves or sums.
func factors(t *Term) []*Term {
	switch {
	case t.op == OpMul:
		return t.args
	case t.op == OpToRat && t.args[0].op == OpMul:
		b, out := t.owner, make([]*Term, len(t.args[0].args))
		for i, a := range t.args[0].args {
			out[i] = b.ToRat(a)
		}
		return out
	}
	return []*Term{t}
}

// monomial is the product of factors which are leaves or, beyond maxExpanded,
// sums. A product of embedded integers is the embedding of their product, so
// that it has one form.
func (b *Builder) monomial(s *Sort, xs, ys []*Term) *Term {
	fs := slices.Concat(xs, ys)
	if s.kind == KindRat && !slices.ContainsFunc(fs, func(t *Term) bool { return t.op != OpToRat }) {
		inner := make([]*Term, len(fs))
		for i, f := range fs {
			inner[i] = f.args[0]
		}
		slices.SortFunc(inner, byKey)
		return b.node(OpToRat, ratSort, b.node(OpMul, intSort, inner...))
	}
	slices.SortFunc(fs, byKey)
	return b.node(OpMul, s, fs...)
}

func (b *Builder) divide(op Op, s *Sort, x, y *Term) *Term {
	if !b.sorted(x, s) || !b.sorted(y, s) {
		return b.bad
	}
	if y.op == OpNum && y.num.Sign() != 0 {
		if op == OpRatDiv {
			return b.Scale(new(big.Rat).Inv(y.num), x)
		}
		if x.op == OpNum {
			q, r := new(big.Int).QuoRem(x.num.Num(), y.num.Num(), new(big.Int))
			if op == OpTruncDiv {
				return b.BigInt(q)
			}
			return b.BigInt(r)
		}
	}
	return b.node(op, s, x, y)
}

// TruncDiv is integer division rounding towards zero, as / in Go and in all
// Gobra code and specifications: TruncDiv(-7, 2) is -3. It is unspecified when
// the divisor is zero.
func (b *Builder) TruncDiv(x, y *Term) *Term { return b.divide(OpTruncDiv, intSort, x, y) }

// TruncMod is the remainder of TruncDiv, as % in Go: it is zero or has the
// sign of x, and TruncMod(-7, 2) is -1. It is unspecified when the divisor is
// zero.
func (b *Builder) TruncMod(x, y *Term) *Term { return b.divide(OpTruncMod, intSort, x, y) }

// RatDiv is the exact quotient of two rationals, unspecified when the divisor
// is zero.
func (b *Builder) RatDiv(x, y *Term) *Term { return b.divide(OpRatDiv, ratSort, x, y) }
