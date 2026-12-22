package logic

import (
	"math/big"
	"slices"
)

// linear is k + sum(coef[t]*t). No key is itself a numeral or a sum.
type linear struct {
	coef map[*Term]*big.Rat
	k    *big.Rat
}

func newLinear() linear { return linear{coef: make(map[*Term]*big.Rat), k: new(big.Rat)} }

// add accumulates f*t.
func (l linear) add(f *big.Rat, t *Term) {
	put := func(f *big.Rat, t *Term) {
		if l.coef[t] == nil {
			l.coef[t] = new(big.Rat)
		}
		l.coef[t].Add(l.coef[t], f)
	}
	switch t.op {
	case OpNum:
		l.k.Add(l.k, new(big.Rat).Mul(f, t.num))
	case OpLin:
		l.k.Add(l.k, new(big.Rat).Mul(f, t.num))
		for i, a := range t.args {
			put(new(big.Rat).Mul(f, t.coef[i]), a)
		}
	default:
		put(f, t)
	}
}

// leaves lists the terms with a nonzero factor by key.
func (l linear) leaves() []*Term {
	var ts []*Term
	for t, c := range l.coef {
		if c.Sign() != 0 {
			ts = append(ts, t)
		}
	}
	slices.SortFunc(ts, byKey)
	return ts
}

func (b *Builder) sum(l linear, s *Sort) *Term {
	ts := l.leaves()
	if len(ts) == 0 {
		return b.mk(Term{op: OpNum, sort: s, num: l.k})
	}
	if len(ts) == 1 && l.k.Sign() == 0 && l.coef[ts[0]].Cmp(big.NewRat(1, 1)) == 0 {
		return ts[0]
	}
	cs := make([]*big.Rat, len(ts))
	for i, t := range ts {
		cs[i] = l.coef[t]
	}
	return b.mk(Term{op: OpLin, sort: s, args: ts, coef: cs, num: l.k})
}

// Int is an integer numeral.
func (b *Builder) Int(v int64) *Term { return b.BigInt(big.NewInt(v)) }

// BigInt is an integer numeral.
func (b *Builder) BigInt(v *big.Int) *Term {
	if v == nil {
		return b.fail("nil numeral")
	}
	return b.mk(Term{op: OpNum, sort: intSort, num: new(big.Rat).SetInt(v)})
}

// Rat is a rational numeral.
func (b *Builder) Rat(v *big.Rat) *Term {
	if v == nil {
		return b.fail("nil numeral")
	}
	return b.mk(Term{op: OpNum, sort: ratSort, num: new(big.Rat).Set(v)})
}

func (b *Builder) numbers(ts ...*Term) bool {
	if !b.usable(ts...) {
		return false
	}
	for _, t := range ts {
		if !t.sort.Numeric() || t.sort.kind != ts[0].sort.kind {
			b.fail("%s has sort %s: operands must be all Int or all Rat", t, t.sort)
			return false
		}
	}
	return true
}

// Add is the sum of one or more numbers of one sort.
func (b *Builder) Add(xs ...*Term) *Term {
	if len(xs) == 0 {
		return b.fail("sum of nothing has no sort")
	}
	if !b.numbers(xs...) {
		return b.bad
	}
	l := newLinear()
	for _, x := range xs {
		l.add(big.NewRat(1, 1), x)
	}
	return b.sum(l, xs[0].sort)
}

// Sub is the difference of two numbers of one sort.
func (b *Builder) Sub(x, y *Term) *Term {
	if !b.numbers(x, y) {
		return b.bad
	}
	return b.sum(difference(x, y), x.sort)
}

func difference(x, y *Term) linear {
	l := newLinear()
	l.add(big.NewRat(1, 1), x)
	l.add(big.NewRat(-1, 1), y)
	return l
}

// Neg is the additive inverse.
func (b *Builder) Neg(x *Term) *Term { return b.Scale(big.NewRat(-1, 1), x) }

// Scale multiplies by a known factor, which must be an integer on Int.
func (b *Builder) Scale(k *big.Rat, x *Term) *Term {
	if !b.numbers(x) {
		return b.bad
	}
	if k == nil || x.sort.kind == KindInt && !k.IsInt() {
		return b.fail("invalid factor for %s", x)
	}
	l := newLinear()
	l.add(k, x)
	return b.sum(l, x.sort)
}

// ToRat embeds the integers in the rationals.
func (b *Builder) ToRat(x *Term) *Term {
	if !b.numbers(x) {
		return b.bad
	}
	if x.sort.kind == KindRat {
		return b.fail("%s is already Rat", x)
	}
	switch x.op {
	case OpNum:
		return b.Rat(x.num)
	case OpLin:
		l := newLinear()
		l.k.Set(x.num)
		for i, a := range x.args {
			l.add(x.coef[i], b.ToRat(a))
		}
		return b.sum(l, ratSort)
	}
	return b.mk(Term{op: OpToRat, sort: ratSort, args: []*Term{x}})
}

// Le is x <= y.
func (b *Builder) Le(x, y *Term) *Term {
	if !b.numbers(x, y) {
		return b.bad
	}
	return b.compare(difference(x, y), x.sort, false)
}

// Lt is x < y.
func (b *Builder) Lt(x, y *Term) *Term {
	if !b.numbers(x, y) {
		return b.bad
	}
	l := difference(x, y)
	if x.sort.kind == KindInt {
		l.k.Add(l.k, big.NewRat(1, 1))
		return b.compare(l, x.sort, false)
	}
	return b.compare(l, x.sort, true)
}

// compare builds l <= 0 or l < 0 so that a comparison and its complement
// share one atom: the leaf of least key has a positive factor.
func (b *Builder) compare(l linear, s *Sort, strict bool) *Term {
	ts := l.leaves()
	if len(ts) == 0 {
		return b.Bool(l.k.Sign() < 0 || !strict && l.k.Sign() == 0)
	}
	scale := new(big.Rat).Inv(new(big.Rat).Abs(l.coef[ts[0]]))
	if s.kind == KindInt {
		scale = new(big.Rat).SetFrac(big.NewInt(1), contentOf(l, ts))
	}
	flip := l.coef[ts[0]].Sign() < 0
	if flip {
		scale.Neg(scale)
	}
	for _, t := range ts {
		l.coef[t].Mul(l.coef[t], scale)
	}
	l.k.Mul(l.k, scale)
	op := OpLe
	if s.kind == KindInt {
		if flip {
			// l <= 0 is -l >= 0. With m = -l and integral leaves, that is
			// not (m <= -1), so not (m + 1 <= 0). Here m's constant may be
			// fractional: leaves + k >= 0 iff leaves + floor(k) >= 0.
			l.k.SetInt(floor(l.k)).Add(l.k, big.NewRat(1, 1))
		} else {
			// leaves + k <= 0 iff leaves + ceil(k) <= 0.
			l.k.Neg(l.k)
			l.k.SetInt(floor(l.k)).Neg(l.k)
		}
	} else if strict != flip {
		// l < 0 stays strict; the complement of m >= 0 is m < 0.
		op = OpLt
	}
	atom := b.mk(Term{op: op, sort: boolSort, args: []*Term{b.sum(l, s)}})
	if flip {
		return b.Not(atom)
	}
	return atom
}

// contentOf is the greatest common divisor of integer factors.
func contentOf(l linear, ts []*Term) *big.Int {
	g := new(big.Int)
	for _, t := range ts {
		g.GCD(nil, nil, g, new(big.Int).Abs(l.coef[t].Num()))
	}
	return g
}

func floor(r *big.Rat) *big.Int { return new(big.Int).Div(r.Num(), r.Denom()) }

// apart decides an equality of numbers which does not depend on any leaf, or
// which no integers satisfy.
func (b *Builder) apart(x, y *Term) (equal, known bool) {
	l := difference(x, y)
	ts := l.leaves()
	if len(ts) == 0 {
		return l.k.Sign() == 0, true
	}
	if x.sort.kind == KindInt {
		r := new(big.Rat).SetFrac(l.k.Num(), contentOf(l, ts))
		return false, !r.IsInt()
	}
	return false, false
}

// Min is the lesser of two numbers of one sort. It is an abbreviation, so no
// procedure needs to know it.
func (b *Builder) Min(x, y *Term) *Term { return b.Ite(b.Le(x, y), x, y) }
