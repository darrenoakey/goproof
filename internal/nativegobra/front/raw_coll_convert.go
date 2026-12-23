package front

import (
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// seq(s) of a Go slice and seq(a) of a Go array, with set and mset of an
// array over them. The rule, from upstream, is in
// docs/parity-lanes/collections/CONVERT.md; the interface is the heap lane's
// (sliceReadable, HeapSliceElement, HeapElement, HeapStore.Read). Not
// compiled.
//
// They are two different things:
//
//   - a slice is a snapshot: a new constant for each evaluation, of which the
//     length is known and an item where it is asked for, and a precondition,
//     some positive amount to every cell within the length
//     (SliceEncoding.scala:655-703). A call without it is
//     load_error:permission_error.
//   - an array is total and structural: the sequence of its n cells, read
//     one by one (ArrayEncoding.scala:200-212). Its permission error is the
//     read's own.

// collLoadError is the error of a conversion without permission. Gobra reads the
// elements with a function that requires them, so the site is load_error in every
// statement, and not that of the statement (SliceEncoding.scala:137,
// ArrayEncoding.scala:234; review V2).
var collLoadError = failure("load_error", "permission_error")

// collSliceSeq is one evaluation of seq(s): its term, the slice, and the store that it
// was read in, which is where its items are, whatever is written later.
type collSliceSeq struct {
	t  *logic.Term
	of heapSlice
	in *HeapStore
}

// collSliceToSeq lowers seq(s) for a heap slice value. In Gobra it is a function that
// requires some permission to each cell (SliceEncoding.scala:672), so its result
// depends on what these cells hold, and ensures the length and the items (:676-695).
//
// Here each evaluation is a new constant. A function of the slice alone would be one
// term before and after a write, whose items are then both the old and the new ones:
// a contradiction, which proves everything (types request 21). The contents are no
// argument, because no term of the store is what the cells of one slice hold; all the
// chunks together change with writes elsewhere, after which Gobra knows that the
// sequence is the same.
//
// What is lost: that two evaluations without a write between them are equal, and each
// item until collSeqPosition states it. So the constant is incomplete: what depends on
// it may be proved, and a counterexample decides nothing.
func (r *jumpRun) collSliceToSeq(s jumpState, v heapSlice, at token.Position) (seq collSliceSeq, out jumpState) {
	h, ok := heapOf(s)
	if !ok || v.elem == nil {
		r.stop(unsupported(at, "a slice without a heap store or without the sort of its element"))
		return seq, s
	}
	// nil when the store cannot say, which is undecided, never a proof.
	readable := sliceReadable(r, s, v)
	if readable == nil {
		r.stop(unsupported(at, "seq of a slice whose cells' permission the store cannot state"))
		return seq, s
	}
	s, ok = heapCheck(r, s, collLoadError, at, readable)
	if !ok || r.err != nil {
		r.stop(unsupported(at, "seq of a slice without permission to its cells"))
		return seq, s
	}
	b := r.logic()
	t := b.Fresh("seq of slice", logic.SeqOf(v.elem))
	r.incomplete(t.Name())
	r.define(t, b.Implies(b.Le(b.Int(0), v.length), b.Eq(b.SeqLen(t), v.length)))
	return collSliceSeq{t: t, of: v, in: h}, s
}

// collSeqPosition states the second ensures for one index: 0 <= i && i < len(s) ==>
// seq(s)[i] === s[i], with s[i] as it was in the store of the evaluation. It has no
// goal of its own: the conversion has asked for the permission.
//
// It is a definition and no fact of the path, so that it joins only what mentions the
// sequence. On every path there is such a sequence: ReadTerm gives equal indices equal
// items where something is held, and elsewhere a new constant that nothing else has.
func (r *jumpRun) collSeqPosition(seq collSliceSeq, i *logic.Term, at token.Position) {
	b, v := r.logic(), seq.of
	loc, facts, err := HeapSliceElement(b, v.array, v.offset, i, heapAlen(b, v.array), v.elem, at)
	if err != nil {
		r.stop(err)
		return
	}
	r.always(facts...)
	item, _, _ := seq.in.ReadTerm(loc)
	inRange := b.And(b.Le(b.Int(0), i), b.Lt(i, v.length))
	r.define(seq.t, b.Implies(inRange, b.Eq(b.SeqAt(seq.t, i), item)))
}

// collArrayToSeq lowers seq(a) for an array in memory: the sequence of its
// n cells, each read through the store. n is the array's length.
// It depends on what is stored, since the items are the values that the store
// has now, and two evaluations without a write between them have equal items.
func (r *jumpRun) collArrayToSeq(s jumpState, ref HeapRef, n int64, elem *logic.Sort, at token.Position) (*logic.Term, jumpState) {
	h, ok := heapOf(s)
	if !ok {
		r.stop(unsupported(at, "an array without a heap store"))
		return nil, s
	}
	b := r.logic()
	length := b.Int(n)
	items := make([]*logic.Term, 0, n)
	for i := int64(0); i < n && r.err == nil; i++ {
		loc, facts, err := HeapElement(b, ref, b.Int(i), length, elem, at)
		if err != nil {
			r.stop(err)
			return nil, s
		}
		for _, f := range facts {
			s = s.knowing(termBool(f))
		}
		value, readFacts, held, ok := h.Read(loc)
		if !ok {
			r.stop(unsupported(at, "an element of an array that no chunk can hold"))
			return nil, s
		}
		// The read's own obligation is where a missing permission is
		// reported: array-convert-fail7 is len(seq(*p)), refused upstream as
		// load_error:permission_error by the read of *p.
		s, ok = heapCheck(r, s, collLoadError, at, held)
		if !ok || r.err != nil {
			r.stop(unsupported(at, "an element of an array read without permission"))
			return nil, s
		}
		for _, f := range readFacts {
			s = s.knowing(termBool(f))
		}
		items = append(items, value)
	}
	if r.err != nil {
		return nil, s
	}
	return b.SeqLit(elem, items...), s
}
