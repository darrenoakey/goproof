package front

// Tests of the heap store's obligations, through smt.Check: a store is
// built, its goals and facts are taken, and a query asks whether a goal
// follows from the facts. No lowering is involved, so these pin the rules
// themselves, each from a control in docs/parity-lanes/heap/controls.
// They are written, not compiled: the hold in docs/parity-lanes/CONTRACT.md
// forbids running them. Both directions are asserted where they matter: a
// store that loses values is as wrong for parity as one that invents them.

import (
	"context"
	"go/token"
	"math/big"
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
	"github.com/darrenoakey/goproof/solver/smt"
)

// heapVerdict asks whether goal follows from facts. Unknown fails the test:
// an undecided query proves nothing and must never pass silently.
func heapVerdict(t *testing.T, b *logic.Builder, facts []*logic.Term, goal *logic.Term) smt.Verdict {
	t.Helper()
	a := smt.Check(context.Background(), b, smt.Query{Assume: facts, Prove: goal}, smt.DefaultLimits())
	if a.Verdict == smt.Unknown {
		t.Fatalf("query undecided: %s: %s", a.Cause, a.Reason)
	}
	return a.Verdict
}

func heapHolds(t *testing.T, b *logic.Builder, facts []*logic.Term, goal *logic.Term) {
	t.Helper()
	if v := heapVerdict(t, b, facts, goal); v != smt.Holds {
		t.Fatalf("want Holds, got %s", v)
	}
}

func heapRefuted(t *testing.T, b *logic.Builder, facts []*logic.Term, goal *logic.Term) {
	t.Helper()
	if v := heapVerdict(t, b, facts, goal); v != smt.Counterexample {
		t.Fatalf("want a counterexample, got %s", v)
	}
}

func heapFrac(n, d int64) *big.Rat { return big.NewRat(n, d) }

// heapTestCell is one int cell: a reference constant and its location.
func heapTestCell(b *logic.Builder, name string) HeapLoc {
	return HeapLoc{Ref: HeapRef{t: b.Const(name, heapRefSort())}, Sort: logic.IntSort()}
}

// heapInhale, heapExhale and heapWrite record an operation's goals and
// facts in order, as a caller must: goals first, then facts.
func heapInhale(t *testing.T, facts []*logic.Term, s *HeapStore, l HeapLoc, a HeapAmount, v *logic.Term) ([]*logic.Term, *HeapStore) {
	t.Helper()
	out, goals, more := s.Inhale(l, a, v)
	return heapTestKnow(t, facts, out, goals, more), out
}

func heapExhale(t *testing.T, facts []*logic.Term, s *HeapStore, l HeapLoc, a HeapAmount) ([]*logic.Term, *HeapStore) {
	t.Helper()
	out, goals, more := s.Exhale(l, a)
	return heapTestKnow(t, facts, out, goals, more), out
}

func heapWrite(t *testing.T, facts []*logic.Term, s *HeapStore, l HeapLoc, v *logic.Term) ([]*logic.Term, *HeapStore) {
	t.Helper()
	out, goals, more := s.Write(l, v)
	return heapTestKnow(t, facts, out, goals, more), out
}

// heapKnow appends the goals to record, the facts to assume, and the store's
// own section 3 facts.
func heapTestKnow(t *testing.T, facts []*logic.Term, s *HeapStore, goals Goals, more HeapFacts) []*logic.Term {
	t.Helper()
	out := append(append([]*logic.Term{}, facts...), goals...)
	out = append(out, more...)
	return append(out, s.Facts(s.Builder())...)
}

// control-two-chunks-one-cell: acc(x, 1/2) twice, exhale 3/4, leaves 1/4.
// A store that matched chunks by written location left 1/2 and proved the
// false assert.
func TestHeapStoreExhaleIsOnePassByPosition(t *testing.T) {
	b := logic.NewBuilder()
	x := heapTestCell(b, "x")
	s := HeapEmpty(b)
	half, _ := HeapFraction(b, 1, 2, token.Position{})
	var facts []*logic.Term
	facts, s = heapInhale(t, facts, s, x, half, nil)
	facts, s = heapInhale(t, facts, s, x, half, nil)
	threeQuarters, _ := HeapFraction(b, 3, 4, token.Position{})
	facts, s = heapExhale(t, facts, s, x, threeQuarters)

	// 1/4 is left, so 1/2 is more than is held: assert acc(x, 1/2) fails.
	heapHolds(t, b, facts, b.Eq(s.Held(x).t, b.Rat(heapFrac(1, 4))))
	heapRefuted(t, b, facts, b.Le(half.t, s.Held(x).t))
}

// control-alias-write-then-false (F3): acc(x,1/2), acc(y,1/2), x == y. The
// write *x = 1 is allowed; after it assert false is REFUTED. A store that
// removed the chunk written x and kept the one written y left held(x) at
// 3/2, contradicted held(x) <= 1, and PROVED assert false.
func TestHeapStoreWriteUpdatesEveryChunkByTerm(t *testing.T) {
	b := logic.NewBuilder()
	x, y := heapTestCell(b, "x"), heapTestCell(b, "y")
	s := HeapEmpty(b)
	half, _ := HeapFraction(b, 1, 2, token.Position{})
	var facts []*logic.Term
	facts, s = heapInhale(t, facts, s, x, half, b.Const("vx", logic.IntSort()))
	facts, s = heapInhale(t, facts, s, y, half, b.Const("vy", logic.IntSort()))
	facts = append(facts, b.Eq(x.Ref.t, y.Ref.t))
	facts = append(facts, s.Facts(b)...)
	// held(x) = 1/2 + 1/2 = 1 when x == y: the write rule holds.
	heapHolds(t, b, facts, b.Le(HeapFull(b).t, s.Held(x).t))

	var after []*logic.Term
	after, s = heapWrite(t, nil, s, x, b.Int(1))
	after = append(after, b.Eq(x.Ref.t, y.Ref.t))
	after = append(after, s.Facts(b)...)
	// held(x) is exactly 1 after the write, not 3/2.
	heapHolds(t, b, after, b.Eq(s.Held(x).t, HeapFull(b).t))
	// assert false must be REFUTED, never proved.
	heapRefuted(t, b, after, b.False())
}

// control-frame-stale-value: the frame keeps {x, 0, 1}; the loop gives
// {x, 1, v}. Sum must NOT relate v to 1: that would prove assert *x == 1
// after a loop that wrote 2. The rule on values is about each chunk's OWN
// amount.
func TestHeapStoreSumRelatesOnlyPositiveOwnAmounts(t *testing.T) {
	b := logic.NewBuilder()
	x := heapTestCell(b, "x")
	one, two := b.Const("v1", logic.IntSort()), b.Const("v2", logic.IntSort())
	full := HeapFull(b)
	// The frame: x given away by the loop's invariant, its old value kept.
	var frameFacts []*logic.Term
	frame := HeapEmpty(b)
	frameFacts, frame = heapInhale(t, frameFacts, frame, x, full, one)
	frameFacts, frame = heapExhale(t, frameFacts, frame, x, full)
	// The body: x held again with a new value.
	bodyFacts, body := heapInhale(t, nil, HeapEmpty(b), x, full, two)
	sum, facts := frame.Sum(b, body)
	all := append(append(append([]*logic.Term{}, frameFacts...), bodyFacts...), facts...)

	// After the loop the value is the body's; the stale claim must not follow.
	heapHolds(t, b, all, b.Eq(two, two))
	heapRefuted(t, b, all, b.Eq(two, one))
	// The frame's chunk is not readable: its own amount is 0.
	heapHolds(t, b, all, b.Eq(frame.Held(x).t, b.Rat(heapFrac(0, 1))))
	heapHolds(t, b, all, b.Eq(sum.Held(x).t, full.t))
}

// control-read-alias-order: acc(y) before acc(x), *x == 1. A read of *x
// that returned y's value under an Ite refuted a true assert. With one
// constant and a fact per chunk, assert *x == 1 is PROVED, also when x == y.
func TestHeapStoreReadPrefersNoChunk(t *testing.T) {
	b := logic.NewBuilder()
	x, y := heapTestCell(b, "x"), heapTestCell(b, "y")
	full := HeapFull(b)
	vx, vy := b.Const("vx", logic.IntSort()), b.Const("vy", logic.IntSort())
	s := HeapEmpty(b)
	var facts []*logic.Term
	facts, s = heapInhale(t, facts, s, y, full, vy)
	facts, s = heapInhale(t, facts, s, x, full, vx)
	facts = append(facts, b.Eq(vx, b.Int(1))) // requires *x == 1

	v, readFacts, held, ok := s.Read(x)
	if !ok {
		t.Fatal("a read of x must be possible: x is held")
	}
	all := append(append(append([]*logic.Term{}, facts...), held), readFacts...)
	// Reading x gives 1, whether or not x == y.
	heapHolds(t, b, all, b.Eq(v, b.Int(1)))
	heapHolds(t, b, append(all, b.Eq(x.Ref.t, y.Ref.t)), b.Eq(v, b.Int(1)))
}

// control-read-after-exhale: x keeps half through a call; after an exhale
// the amounts are Ite terms, not numerals. The value was kept, so
// assert *x == 1 is PROVED.
func TestHeapStoreReadNeedsNoNumeral(t *testing.T) {
	b := logic.NewBuilder()
	x := heapTestCell(b, "x")
	vx := b.Const("vx", logic.IntSort())
	s := HeapEmpty(b)
	var facts []*logic.Term
	facts, s = heapInhale(t, facts, s, x, HeapFull(b), vx)
	facts, s = heapExhale(t, facts, s, x, mustFraction(b, 1, 2))     // take(x)
	facts, s = heapInhale(t, facts, s, x, mustFraction(b, 1, 2), vx) // ensures acc(x, 1/2): the same value
	facts = append(facts, b.Eq(vx, b.Int(1)))

	v, readFacts, held, ok := s.Read(x)
	if !ok {
		t.Fatal("a read of x must be possible: x holds 1/2")
	}
	all := append(append(append([]*logic.Term{}, facts...), held), readFacts...)
	heapHolds(t, b, all, b.Eq(v, b.Int(1)))
}

// control-read-same-twice: acc(x) inhaled with no value. Two reads must
// agree: each chunk has one value, made once at inhale.
func TestHeapStoreInhaledChunkHasOneValue(t *testing.T) {
	b := logic.NewBuilder()
	x := heapTestCell(b, "x")
	s := HeapEmpty(b)
	facts, s := heapInhale(t, nil, s, x, HeapFull(b), nil)
	if s.Chunks()[0].Value == nil {
		t.Fatal("Inhale must store a value")
	}
	a, fa, ha, _ := s.Read(x)
	c, fc, hc, _ := s.Read(x)
	all := append(append(append([]*logic.Term{}, facts...), ha, hc), append(fa, fc...)...)
	heapHolds(t, b, all, b.Eq(a, c)) // assert a == b
}

// control-negative-amount: p == -1/2. The goals put 0 <= p FIRST, so a
// caller that records them in order ends the path before any share is
// taken. Without that goal Le(p, held) passes and the store would gain.
func TestHeapStoreNegativeAmountIsRefusedFirst(t *testing.T) {
	b := logic.NewBuilder()
	x := heapTestCell(b, "x")
	s := HeapEmpty(b)
	facts, s := heapInhale(t, nil, s, x, mustFraction(b, 1, 2), nil)
	pa, err := HeapOfTerm(b.Rat(heapFrac(-1, 2)), token.Position{})
	if err != nil {
		t.Fatal(err)
	}
	_, goals, _ := s.Exhale(x, pa)
	if len(goals) != 2 {
		t.Fatalf("want two goals, 0 <= p then the demand; got %d", len(goals))
	}
	// The first goal is 0 <= p, and p == -1/2 makes it FALSE: the path ends
	// there and the write is never reached. The demand alone would have held.
	heapRefuted(t, b, facts, goals[0])
	heapHolds(t, b, facts, goals[1])
}

// control-field-pointer-plain-pointer (F22): p.val and *x are one cell when
// x == &p.val, because &p.val is field_0(p) and *x is x.
func TestHeapStoreFieldAndPointerAreOneCell(t *testing.T) {
	b := logic.NewBuilder()
	p := HeapRef{t: b.Const("p", heapRefSort())}
	val, fieldFacts := HeapField(b, p, 0, logic.IntSort())
	x := heapTestCell(b, "x")
	s := HeapEmpty(b)
	facts, s := heapInhale(t, fieldFacts, s, val, HeapFull(b), b.Const("v", logic.IntSort()))
	// x == &p.val, i.e. x == field_0(p)
	facts = append(facts, b.Eq(x.Ref.t, val.Ref.t))
	// acc(x) in set is the permission acc(&p.val) gave.
	heapHolds(t, b, facts, b.Le(HeapFull(b).t, s.Held(x).t))
	// And the inverse fact holds: rev_0(field_0(p)) == p.
	heapHolds(t, b, fieldFacts, b.Eq(b.Apply(heapRevFunc(b, 0), val.Ref.t), p.t))
	// A nil struct has nil fields.
	heapHolds(t, b, fieldFacts, b.Implies(b.Eq(p.t, HeapNilRef(b).t), b.Eq(val.Ref.t, HeapNilRef(b).t)))
}

// control-only-nil-has-nil-fields (PROOFS2 P31): only nil has nil fields.
// With p != nil, &p.x != nil follows from the axioms alone: were field_0(p)
// nil, p would be rev_0(nil), which is nil. The test also checks that the
// fact is load-bearing: from the two facts Gobra's domain has, rev_0(field_0
// (p)) == p and field_0(nil) == nil, the goal does NOT follow, since nothing
// says what rev_0(nil) is.
func TestHeapStoreOnlyNilHasNilFields(t *testing.T) {
	b := logic.NewBuilder()
	nilRef := HeapNilRef(b)
	p := HeapRef{t: b.Const("p", heapRefSort())}
	field, ff := HeapField(b, p, 0, logic.IntSort())
	before := ff[:2] // the facts as they were before P31
	notNilP := b.Not(b.Eq(p.t, nilRef.t))
	goal := b.Not(b.Eq(field.Ref.t, nilRef.t))
	// Without the nil case of the inverse, the goal is not proved.
	heapRefuted(t, b, append([]*logic.Term{notNilP}, before...), goal)
	// With it, it is; and so for a field of a field.
	heapHolds(t, b, append([]*logic.Term{notNilP}, ff...), goal)
	inner, fi := HeapField(b, HeapRef{t: field.Ref.t}, 1, logic.IntSort())
	both := append(append([]*logic.Term{notNilP}, ff...), fi...)
	heapHolds(t, b, both, b.Not(b.Eq(inner.Ref.t, nilRef.t)))
	// The inverse applied to nil is nil, and to a non-nil field is non-nil.
	heapHolds(t, b, ff, b.Eq(b.Apply(heapRevFunc(b, 0), nilRef.t), nilRef.t))
	heapHolds(t, b, ff, b.Implies(b.Not(b.Eq(field.Ref.t, nilRef.t)), b.Not(b.Eq(b.Apply(heapRevFunc(b, 0), field.Ref.t), nilRef.t))))

	// The same for arrays: first(nil) == nil and second(nil) == 0.
	a := HeapRef{t: b.Const("a", heapRefSort())}
	length := b.Int(2)
	e0, ef0, err := HeapElement(b, a, b.Int(0), length, logic.IntSort(), token.Position{})
	if err != nil {
		t.Fatal(err)
	}
	e1, ef1, err := HeapElement(b, a, b.Int(1), length, logic.IntSort(), token.Position{})
	if err != nil {
		t.Fatal(err)
	}
	notNilA := b.Not(b.Eq(a.t, nilRef.t))
	all := []*logic.Term{notNilA, b.Eq(length, b.Int(2))}
	all = append(all, ef0...)
	all = append(all, ef1...)
	heapHolds(t, b, all, b.Not(b.Eq(e0.Ref.t, nilRef.t)))
	heapHolds(t, b, all, b.Not(b.Eq(e1.Ref.t, nilRef.t)))
	heapHolds(t, b, ef0, b.Eq(b.Apply(heapFirstFunc(b), nilRef.t), nilRef.t))
	heapHolds(t, b, ef0, b.Eq(b.Apply(heapSecondFunc(b), nilRef.t), b.Int(0)))
	// The nil side, which was there before, still holds: an element of the
	// nil array is nil.
	heapHolds(t, b, ef0, b.Implies(b.Eq(a.t, nilRef.t), b.Eq(e0.Ref.t, nilRef.t)))
}

// control-two-fields-apart: the inverses do not make two fields differ.
// They differ through held <= 1 while 1 is held at each: were field_0(p) ==
// field_1(p), held there would be 2.
func TestHeapStoreTwoFieldsAreApart(t *testing.T) {
	b := logic.NewBuilder()
	p := HeapRef{t: b.Const("p", heapRefSort())}
	a, fa := HeapField(b, p, 0, logic.IntSort())
	c, fb := HeapField(b, p, 1, logic.IntSort())
	s := HeapEmpty(b)
	var facts []*logic.Term
	facts, s = heapInhale(t, append(append(facts, fa...), fb...), s, a, HeapFull(b), b.Const("va", logic.IntSort()))
	facts, s = heapInhale(t, facts, s, c, HeapFull(b), b.Const("vc", logic.IntSort()))
	// The facts alone do not equate the two cells, and the held <= 1 fact
	// forces them apart.
	heapRefuted(t, b, facts, b.Eq(a.Ref.t, c.Ref.t))
	heapHolds(t, b, facts, b.Not(b.Eq(a.Ref.t, c.Ref.t)))
}

// control-slice-element-is-array-element: s[1] and s[1:][0] are one cell,
// elem(sarray(s), 1). With the slice itself in elem, first would prove them
// different and prove the old value after a write.
func TestHeapStoreSliceElementsAreArrayElements(t *testing.T) {
	b := logic.NewBuilder()
	arr := HeapRef{t: b.Const("arr", heapRefSort())}
	length := b.Int(2)
	s1, ef1, err := HeapElement(b, arr, b.Int(1), length, logic.IntSort(), token.Position{})
	if err != nil {
		t.Fatal(err)
	}
	// t := s[1:]: offset 1; t[0] is element offset + 0 of the same array.
	t0, ef2, err := HeapSliceElement(b, arr, b.Int(1), b.Int(0), length, logic.IntSort(), token.Position{})
	if err != nil {
		t.Fatal(err)
	}
	s := HeapEmpty(b)
	facts, s := heapInhale(t, append(ef1, ef2...), s, s1, HeapFull(b), b.Int(3))
	// One cell: the element of s and the element of t are the same reference.
	heapHolds(t, b, facts, b.Eq(s1.Ref.t, t0.Ref.t))

	// t[0] = 5 writes that one cell. Then Read s[1], with the facts it
	// returns: the value is 5 (Holds) and it is not 3 (Counterexample).
	var after []*logic.Term
	after, s = heapWrite(t, nil, s, t0, b.Int(5))
	v, readFacts, held, ok := s.Read(s1)
	if !ok {
		t.Fatal("a read of s[1] must be possible: it is held in full")
	}
	all := append(append(append([]*logic.Term{}, after...), held), readFacts...)
	heapHolds(t, b, all, b.Eq(v, b.Int(5)))
	heapRefuted(t, b, all, b.Eq(v, b.Int(3)))
}

// Nil arrays: for a == nil every element is nil, and the bounds facts do not
// apply. Without the nil case the two facts together would be contradictory.
func TestHeapStoreNilArrayHasNilElements(t *testing.T) {
	b := logic.NewBuilder()
	arr := HeapRef{t: HeapNilRef(b).t}
	e, ef, err := HeapElement(b, arr, b.Int(0), b.Int(0), logic.IntSort(), token.Position{})
	if err != nil {
		t.Fatal(err)
	}
	// elem(nil, 0) == nil follows.
	heapHolds(t, b, ef, b.Eq(e.Ref.t, HeapNilRef(b).t))
	// The facts are consistent: false does not follow from them.
	heapRefuted(t, b, ef, b.False())
}

func mustFraction(b *logic.Builder, n, d int64) HeapAmount {
	a, err := HeapFraction(b, n, d, token.Position{})
	if err != nil {
		panic(err)
	}
	return a
}

// Two cells whose values have different sorts are never one cell, and their
// values are not compared: an equation between sorts fails the builder, and
// with it every query of the function.
func TestHeapStoreFactsOfTwoSorts(t *testing.T) {
	b := logic.NewBuilder()
	x := heapTestCell(b, "x")
	y := HeapLoc{Ref: HeapRef{t: b.Const("y", heapRefSort())}, Sort: logic.BoolSort()}
	s, _, _ := HeapEmpty(b).Inhale(x, HeapFull(b), nil)
	s, _, _ = s.Inhale(y, HeapFull(b), nil)
	s.Facts(b)
	if err := b.Err(); err != nil {
		t.Fatal(err)
	}
}
