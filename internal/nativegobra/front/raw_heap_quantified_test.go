package front

import (
	"testing"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Quantified chunks on the store alone, as raw_heap_store_test.go does it for
// single ones. The programs are the quantified-* controls.

// heapTestRange is permission to the elements lo <= i < hi of the array a.
func heapTestRange(b *logic.Builder, a *logic.Term, lo, hi int64, p HeapAmount) HeapChunk {
	i := b.Fresh("i", logic.IntSort())
	ref := HeapRef{t: b.Apply(heapElemFunc(b), a, i)}
	when := b.And(b.Le(b.Int(lo), i), b.Lt(i, b.Int(hi)))
	return HeapQuantified(b, []*logic.Term{i}, when, HeapLoc{Ref: ref, Sort: logic.IntSort()}, p)
}

func heapTestElem(b *logic.Builder, a *logic.Term, i *logic.Term) HeapLoc {
	return HeapLoc{Ref: HeapRef{t: b.Apply(heapElemFunc(b), a, i)}, Sort: logic.IntSort()}
}

func heapInhaleAll(t *testing.T, facts []*logic.Term, s *HeapStore, c HeapChunk) ([]*logic.Term, *HeapStore) {
	t.Helper()
	out, goals, more := s.InhaleAll(c, nil)
	return heapTestKnow(t, facts, out, goals, more), out
}

// control-quantified-cells: every cell of the range is held, none outside is
// shown to be, and a write to one keeps the value of another.
func TestHeapQuantifiedHeld(t *testing.T) {
	b := logic.NewBuilder()
	a := b.Const("a", heapRefSort())
	facts, s := heapInhaleAll(t, nil, HeapEmpty(b), heapTestRange(b, a, 0, 5, HeapFull(b)))
	k := b.Const("k", logic.IntSort())
	inside := append(facts, b.Le(b.Int(0), k), b.Lt(k, b.Int(5)))
	heapHolds(t, b, inside, b.Le(HeapFull(b).t, s.Held(heapTestElem(b, a, k)).t))

	two := heapTestElem(b, a, b.Int(2))
	before, _, _ := s.ReadTerm(two)
	after, _, _ := s.Write(heapTestElem(b, a, b.Int(1)), b.Int(7))
	// Were the two cells one, 1 would be held at it twice.
	value, _, _ := after.ReadTerm(two)
	known := append(append([]*logic.Term{}, facts...), after.Facts(b)...)
	known = append(known, b.Not(b.Eq(two.Ref.t, heapTestElem(b, a, b.Int(1)).Ref.t)))
	heapHolds(t, b, known, b.Eq(value, before))
}

// control-quantified-given-away: what is given up is gone, and the rest stays.
func TestHeapQuantifiedGivenAway(t *testing.T) {
	b := logic.NewBuilder()
	a := b.Const("a", heapRefSort())
	facts, s := heapInhaleAll(t, nil, HeapEmpty(b), heapTestRange(b, a, 0, 3, HeapFull(b)))
	out, goals, more := s.ExhaleAll(heapTestRange(b, a, 0, 2, HeapFull(b)), false)
	// The elements of an array are different cells.
	i := b.Var("0.0 Int", logic.IntSort())
	at := b.Apply(heapElemFunc(b), a, i)
	facts = append(facts, b.Forall([]*logic.Term{i}, [][]*logic.Term{{at}}, b.Eq(b.Apply(heapSecondFunc(b), at), i)))
	for _, g := range goals {
		heapHolds(t, b, facts, g)
	}
	facts = append(append(append(facts, goals...), more...), out.Facts(b)...)
	heapHolds(t, b, facts, b.Le(HeapFull(b).t, out.Held(heapTestElem(b, a, b.Int(2))).t))
	heapHolds(t, b, facts, b.Eq(out.Held(heapTestElem(b, a, b.Int(1))).t, heapZero(b)))
}

// control-quantified-outside-given: a cell that is known only by an equation
// is found, whatever second says of it.
func TestHeapQuantifiedFindsAnyCell(t *testing.T) {
	b := logic.NewBuilder()
	a, d := b.Const("a", heapRefSort()), heapTestCell(b, "d")
	facts, s := heapInhale(t, nil, HeapEmpty(b), d, HeapFull(b), nil)
	facts = append(facts, b.Eq(d.Ref.t, heapTestElem(b, a, b.Int(0)).Ref.t))
	out, goals, more := s.ExhaleAll(heapTestRange(b, a, 0, 1, HeapFull(b)), false)
	facts = append(append(facts, goals...), more...)
	heapHolds(t, b, facts, b.Eq(out.Held(d).t, heapZero(b)))
}

// Facts of two chunks over the same names, and of cells of another sort, are
// terms that the builder accepts.
func TestHeapQuantifiedFactsAreTerms(t *testing.T) {
	b := logic.NewBuilder()
	a := b.Const("a", heapRefSort())
	c := heapTestRange(b, a, 0, 3, HeapFull(b))
	s, _, _ := HeapEmpty(b).InhaleAll(c, nil)
	s, _, _ = s.InhaleAll(heapTestRange(b, a, 3, 5, HeapFull(b)), nil)
	s, _, _ = s.Inhale(HeapLoc{Ref: HeapRef{t: b.Const("y", heapRefSort())}, Sort: logic.BoolSort()}, HeapFull(b), nil)
	s.Facts(b)
	if err := b.Err(); err != nil {
		t.Fatal(err)
	}
}
