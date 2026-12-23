package smt

import (
	"math/big"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Every lemma in this file and in demand.go is true in every interpretation,
// for some choice of the fresh constants in it. Soundness of Holds rests on
// that; which lemmas are added, and when, affects only completeness.

func (e *engine) sum(xs []*logic.Term) *logic.Term {
	return e.b.Add(append([]*logic.Term{e.b.Int(0)}, xs...)...)
}

// one is 1 if c and otherwise 0.
func (e *engine) one(c *logic.Term) *logic.Term { return e.b.Ite(c, e.b.Int(1), e.b.Int(0)) }

// among says that x is one of ys.
func (e *engine) among(x *logic.Term, ys []*logic.Term) *logic.Term {
	eqs := make([]*logic.Term, len(ys))
	for i, y := range ys {
		eqs[i] = e.b.Eq(x, y)
	}
	return e.b.Or(eqs...)
}

// within says 0 <= i < len(s).
func (e *engine) within(s, i *logic.Term) *logic.Term {
	return e.b.And(e.b.Le(e.b.Int(0), i), e.b.Lt(i, e.b.SeqLen(s)))
}

// skipped is the number of items of s which the term d = SeqDrop(s, n) omits.
func (e *engine) skipped(d *logic.Term) *logic.Term {
	return e.b.Sub(e.b.SeqLen(d.Args()[0]), e.b.SeqLen(d))
}

// occurrences of x in a set or multiset.
func (e *engine) occurrences(m, x *logic.Term) *logic.Term {
	if m.Sort().Kind() == logic.KindSet {
		return e.one(e.b.SetHas(m, x))
	}
	return e.b.BagCount(m, x)
}

func (e *engine) size(m *logic.Term) *logic.Term {
	if m.Sort().Kind() == logic.KindSet {
		return e.b.SetCard(m)
	}
	return e.b.BagCard(m)
}

// define adds what is true of a term by its outermost operation alone.
func (e *engine) define(t *logic.Term) error {
	b, xs := e.b, t.Args()
	if err := e.defineSort(t); err != nil {
		return err
	}
	switch t.Op() {
	case logic.OpIte:
		return e.assertAll(b.Implies(xs[0], b.Eq(t, xs[1])), b.Or(xs[0], b.Eq(t, xs[2])))
	case logic.OpEq:
		if xs[0].Sort().Numeric() {
			le, ge := b.Le(xs[0], xs[1]), b.Le(xs[1], xs[0])
			return e.assertAll(b.Implies(t, le), b.Implies(t, ge), b.Or(t, b.Not(le), b.Not(ge)))
		}
		if xs[0].Sort().Kind() == logic.KindData {
			return e.defineDataEq(t, xs[0], xs[1])
		}
	case logic.OpRank:
		return e.assert(b.Le(b.Int(0), t))
	case logic.OpForall:
		return e.parts(t)
	case logic.OpTruncDiv, logic.OpTruncMod, logic.OpRatDiv:
		return e.defineQuotient(t, xs[0], xs[1])
	case logic.OpSeqLen:
		return e.defineLength(t, xs[0])
	case logic.OpSeqAt:
		return e.defineItem(t, xs[0], xs[1])
	case logic.OpSeqHas:
		return e.defineMember(t, xs[0], xs[1])
	case logic.OpSetHas:
		return e.defineSetHas(t, xs[0], xs[1])
	case logic.OpBagCount:
		return e.defineCount(t, xs[0], xs[1])
	case logic.OpSetCard, logic.OpBagCard:
		return e.defineSize(t, xs[0])
	case logic.OpSelect:
		a := xs[0]
		switch a.Op() {
		case logic.OpArrayFill:
			return e.assert(b.Eq(t, a.Args()[0]))
		case logic.OpStore:
			hit := b.Eq(xs[1], a.Args()[1])
			return e.assertAll(b.Implies(hit, b.Eq(t, a.Args()[2])), b.Or(hit, b.Eq(t, b.Select(a.Args()[0], xs[1]))))
		}
	case logic.OpDictGet:
		// A key absent from the smaller dictionary stays unspecified: the two
		// dictionaries differ, so nothing relates their unspecified values.
		if d := xs[0]; d.Op() == logic.OpDictPut {
			ys := d.Args()
			hit, old := b.Eq(xs[1], ys[1]), b.SetHas(b.DictKeys(ys[0]), xs[1])
			return e.assertAll(b.Implies(hit, b.Eq(t, ys[2])), b.Or(hit, b.Not(old), b.Eq(t, b.DictGet(ys[0], xs[1]))))
		}
	}
	return nil
}

// defineSort adds what is true of a term by its sort.
func (e *engine) defineSort(t *logic.Term) error {
	b, s := e.b, t.Sort()
	switch s.Kind() {
	case logic.KindData:
		return e.defineData(t)
	case logic.KindSeq:
		if err := e.register(b.SeqLen(t)); err != nil {
			return err
		}
		return e.assert(b.Le(b.Int(0), b.SeqLen(t)))
	case logic.KindOption:
		none := b.None(s.Elem())
		switch t.Op() {
		case logic.OpNone:
			return nil
		case logic.OpSome:
			return e.assert(b.Not(b.Eq(t, none)))
		}
		return e.assertAll(
			b.Iff(b.IsSome(t), b.Not(b.Eq(t, none))),
			b.Implies(b.IsSome(t), b.Eq(t, b.Some(b.Get(t)))))
	case logic.KindDict:
		keys := b.DictKeys(t)
		switch t.Op() {
		case logic.OpDictEmpty:
			return e.assert(b.Eq(keys, b.SetLit(s.Elem())))
		case logic.OpDictPut:
			old := b.DictKeys(t.Args()[0])
			return e.assertAll(
				b.Eq(keys, b.SetUnion(old, b.SetLit(s.Elem(), t.Args()[1]))),
				b.Eq(b.DictGet(t, t.Args()[1]), t.Args()[2]))
		}
		return e.register(keys)
	}
	return nil
}

func (e *engine) defineLength(t, s *logic.Term) error {
	b, xs, zero := e.b, s.Args(), e.b.Int(0)
	is := func(x *logic.Term) error { return e.assert(b.Eq(t, x)) }
	switch s.Op() {
	case logic.OpSeqLit:
		return is(b.Int(int64(len(xs))))
	case logic.OpSeqRange:
		return is(b.Ite(b.Le(xs[0], xs[1]), b.Sub(xs[1], xs[0]), zero))
	case logic.OpSeqConcat:
		return is(b.Add(b.SeqLen(xs[0]), b.SeqLen(xs[1])))
	case logic.OpSeqUpdate:
		return is(b.SeqLen(xs[0]))
	case logic.OpSeqTake, logic.OpSeqDrop:
		n := b.SeqLen(xs[0])
		cut := b.Ite(b.Le(xs[1], zero), zero, b.Ite(b.Le(n, xs[1]), n, xs[1]))
		if s.Op() == logic.OpSeqDrop {
			cut = b.Sub(n, cut)
		}
		return is(cut)
	}
	return nil
}

func (e *engine) defineItem(t, s, i *logic.Term) error {
	b, xs := e.b, s.Args()
	in := e.within(s, i)
	when := func(c, x *logic.Term) error { return e.assert(b.Implies(b.And(in, c), b.Eq(t, x))) }
	switch s.Op() {
	case logic.OpSeqLit:
		for k, x := range xs {
			if err := e.assert(b.Implies(b.Eq(i, b.Int(int64(k))), b.Eq(t, x))); err != nil {
				return err
			}
		}
	case logic.OpSeqRange:
		return when(b.True(), b.Add(xs[0], i))
	case logic.OpSeqConcat:
		n := b.SeqLen(xs[0])
		if err := when(b.Lt(i, n), b.SeqAt(xs[0], i)); err != nil {
			return err
		}
		return when(b.Le(n, i), b.SeqAt(xs[1], b.Sub(i, n)))
	case logic.OpSeqTake:
		return when(b.True(), b.SeqAt(xs[0], i))
	case logic.OpSeqDrop:
		return when(b.True(), b.SeqAt(xs[0], b.Add(i, e.skipped(s))))
	case logic.OpSeqUpdate:
		if err := when(b.Eq(i, xs[1]), xs[2]); err != nil {
			return err
		}
		return when(b.Not(b.Eq(i, xs[1])), b.SeqAt(xs[0], i))
	}
	return nil
}

func (e *engine) defineMember(t, s, x *logic.Term) error {
	b, xs := e.b, s.Args()
	switch s.Op() {
	case logic.OpSeqLit:
		return e.assert(b.Iff(t, e.among(x, xs)))
	case logic.OpSeqRange:
		return e.assert(b.Iff(t, b.And(b.Le(xs[0], x), b.Lt(x, xs[1]))))
	case logic.OpSeqConcat:
		return e.assert(b.Iff(t, b.Or(b.SeqHas(xs[0], x), b.SeqHas(xs[1], x))))
	case logic.OpSeqTake, logic.OpSeqDrop:
		return e.assert(b.Implies(t, b.SeqHas(xs[0], x)))
	}
	return nil
}

func (e *engine) defineSetHas(t, s, x *logic.Term) error {
	b, xs := e.b, s.Args()
	is := func(p *logic.Term) error { return e.assert(b.Iff(t, p)) }
	switch s.Op() {
	case logic.OpSetLit:
		return is(e.among(x, xs))
	case logic.OpSetUnion:
		return is(b.Or(b.SetHas(xs[0], x), b.SetHas(xs[1], x)))
	case logic.OpSetInter:
		return is(b.And(b.SetHas(xs[0], x), b.SetHas(xs[1], x)))
	case logic.OpSetMinus:
		return is(b.And(b.SetHas(xs[0], x), b.Not(b.SetHas(xs[1], x))))
	case logic.OpSeqToSet:
		return is(b.SeqHas(xs[0], x))
	case logic.OpBagToSet:
		return is(b.Lt(b.Int(0), b.BagCount(xs[0], x)))
	}
	return nil
}

func (e *engine) defineCount(t, m, x *logic.Term) error {
	b, xs, zero := e.b, m.Args(), e.b.Int(0)
	is := func(n *logic.Term) error { return e.assert(b.Eq(t, n)) }
	if err := e.assert(b.Le(zero, t)); err != nil {
		return err
	}
	switch m.Op() {
	case logic.OpBagLit:
		hits := make([]*logic.Term, len(xs))
		for i, y := range xs {
			hits[i] = e.one(b.Eq(x, y))
		}
		return is(e.sum(hits))
	case logic.OpBagUnion:
		return is(b.Add(b.BagCount(xs[0], x), b.BagCount(xs[1], x)))
	case logic.OpBagInter:
		p, q := b.BagCount(xs[0], x), b.BagCount(xs[1], x)
		return is(b.Ite(b.Le(p, q), p, q))
	case logic.OpBagMinus:
		p, q := b.BagCount(xs[0], x), b.BagCount(xs[1], x)
		return is(b.Ite(b.Le(p, q), zero, b.Sub(p, q)))
	case logic.OpSetToBag:
		return is(e.one(b.SetHas(xs[0], x)))
	case logic.OpSeqToBag:
		return e.defineSeqCount(t, xs[0], x)
	}
	return nil
}

func (e *engine) defineSeqCount(t, s, x *logic.Term) error {
	b, xs, zero := e.b, s.Args(), e.b.Int(0)
	count := func(s *logic.Term) *logic.Term { return b.BagCount(b.SeqToBag(s), x) }
	is := func(n *logic.Term) error { return e.assert(b.Eq(t, n)) }
	if err := e.assertAll(b.Iff(b.Lt(zero, t), b.SeqHas(s, x)), b.Le(t, b.SeqLen(s))); err != nil {
		return err
	}
	switch s.Op() {
	case logic.OpSeqLit:
		hits := make([]*logic.Term, len(xs))
		for i, y := range xs {
			hits[i] = e.one(b.Eq(x, y))
		}
		return is(e.sum(hits))
	case logic.OpSeqRange:
		return is(e.one(b.And(b.Le(xs[0], x), b.Lt(x, xs[1]))))
	case logic.OpSeqConcat:
		return is(b.Add(count(xs[0]), count(xs[1])))
	case logic.OpSeqTake, logic.OpSeqDrop:
		// Both cut at the same place, so together they are the whole.
		return e.assert(b.Eq(count(xs[0]), b.Add(count(b.SeqTake(xs[0], xs[1])), count(b.SeqDrop(xs[0], xs[1])))))
	case logic.OpSeqUpdate:
		in := e.within(xs[0], xs[1])
		gain := b.Sub(e.one(b.Eq(xs[2], x)), e.one(b.Eq(b.SeqAt(xs[0], xs[1]), x)))
		return is(b.Add(count(xs[0]), b.Ite(in, gain, zero)))
	}
	return nil
}

// defineSize treats the sizes of sets and multisets alike where they agree.
func (e *engine) defineSize(t, m *logic.Term) error {
	b, xs := e.b, m.Args()
	if err := e.assert(b.Le(b.Int(0), t)); err != nil {
		return err
	}
	inter := func() *logic.Term {
		if m.Sort().Kind() == logic.KindSet {
			return b.SetCard(b.SetInter(xs[0], xs[1]))
		}
		return b.BagCard(b.BagInter(xs[0], xs[1]))
	}
	// The part of x outside y; for multisets, what x has more of.
	outside := func(x, y *logic.Term) *logic.Term { return e.size(e.minus(x, y)) }
	switch m.Op() {
	case logic.OpSetLit:
		return e.assert(b.Eq(t, e.distinctSum(xs, func(*logic.Term) *logic.Term { return b.Int(1) })))
	case logic.OpBagLit:
		return e.assert(b.Eq(t, b.Int(int64(len(xs)))))
	case logic.OpSetUnion:
		return e.assert(b.Eq(b.Add(t, inter()), b.Add(b.SetCard(xs[0]), b.SetCard(xs[1]))))
	case logic.OpBagUnion:
		return e.assert(b.Eq(t, b.Add(b.BagCard(xs[0]), b.BagCard(xs[1]))))
	case logic.OpSetInter, logic.OpBagInter:
		// Each operand is the common part and the rest. For multisets,
		// min(p, q) + max(p-q, 0) = p for the counts of every element.
		return e.assertAll(
			b.Eq(b.Add(t, outside(xs[0], xs[1])), e.size(xs[0])),
			b.Eq(b.Add(t, outside(xs[1], xs[0])), e.size(xs[1])))
	case logic.OpSetMinus, logic.OpBagMinus:
		return e.assert(b.Eq(b.Add(t, inter()), e.size(xs[0])))
	case logic.OpSeqToSet:
		if xs[0].Op() == logic.OpSeqRange {
			return e.assert(b.Eq(t, b.SeqLen(xs[0])))
		}
		return e.assert(b.Le(t, b.SeqLen(xs[0])))
	case logic.OpBagToSet:
		return e.assert(b.Le(t, b.BagCard(xs[0])))
	case logic.OpSeqToBag:
		return e.assert(b.Eq(t, b.SeqLen(xs[0])))
	case logic.OpSetToBag:
		return e.assert(b.Eq(t, b.SetCard(xs[0])))
	}
	return nil
}

func (e *engine) minus(x, y *logic.Term) *logic.Term {
	if x.Sort().Kind() == logic.KindSet {
		return e.b.SetMinus(x, y)
	}
	return e.b.BagMinus(x, y)
}

// distinctSum adds f(x) over xs, taking equal elements once.
func (e *engine) distinctSum(xs []*logic.Term, f func(*logic.Term) *logic.Term) *logic.Term {
	parts := make([]*logic.Term, len(xs))
	for i, x := range xs {
		parts[i] = e.b.Ite(e.among(x, xs[:i]), e.b.Int(0), f(x))
	}
	return e.sum(parts)
}

func isInt(r *big.Rat, n int) bool { return r.Cmp(big.NewRat(int64(n), 1)) == 0 }
