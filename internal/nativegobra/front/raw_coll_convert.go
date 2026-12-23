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
//   - a slice is a snapshot: an uninterpreted function of (array, offset,
//     length), with len(result) == len(s) as its only standing post, and a
//     precondition, some positive amount to every cell within the length
//     (SliceEncoding.scala:670-703). A call without it is
//     load_error:permission_error.
//   - an array is total and structural: the sequence of its n cells, read
//     one by one (ArrayEncoding.scala:200-212). Its permission error is the
//     read's own.

// collLoadError is the error of a conversion without permission. Gobra reads the
// elements with a function that requires them, so the site is load_error in every
// statement, and not that of the statement (SliceEncoding.scala:137,
// ArrayEncoding.scala:234; review V2).
var collLoadError = failure("load_error", "permission_error")

// collSliceToSeqFunc is sliceToSeq_T: Ref x Int x Int -> Seq[T], one function
// per element sort, with a stable name.
func collSliceToSeqFunc(b *logic.Builder, elem *logic.Sort) *logic.Func {
	return b.Func("gobra:ssliceToSeq_"+elem.String(), []*logic.Sort{heapRefSort(), logic.IntSort(), logic.IntSort()}, logic.SeqOf(elem))
}

// collSliceToSeq lowers seq(s) for a heap slice value: the function applied
// to the slice's terms, with its precondition recorded first and its length
// post stated. Positions are stated where they are used (collSeqPosition).
func (r *jumpRun) collSliceToSeq(s jumpState, v heapSlice, at token.Position) (*logic.Term, jumpState) {
	if v.elem == nil {
		r.stop(unsupported(at, "a slice without the sort of its element"))
		return nil, s
	}
	elem := v.elem
	// The precondition: ssliceToSeq's requires. nil when the store cannot say,
	// which is undecided, never a proof.
	readable := sliceReadable(r, s, v)
	if readable == nil {
		r.stop(unsupported(at, "seq of a slice whose cells' permission the store cannot state"))
		return nil, s
	}
	s, ok := heapCheck(r, s, collLoadError, at, readable)
	if !ok || r.err != nil {
		r.stop(unsupported(at, "seq of a slice without permission to its cells"))
		return nil, s
	}
	b := r.logic()
	t := b.Apply(collSliceToSeqFunc(b, elem), v.array.t, v.offset, v.length)
	// len(result) == len(s)
	s = s.knowing(termBool(b.Eq(b.SeqLen(t), v.length)))
	return t, s
}

// collSeqPosition states sliceToSeq(s)[i] === s[i] for one index term, by
// reading that one cell: the value v the store gives, the facts that tie it
// to the chunks, and the read's own obligation 0 < held(cell), which is
// load_error:permission_error (HeapStore.Read).
func (r *jumpRun) collSeqPosition(s jumpState, seq *logic.Term, v heapSlice, i *logic.Term, at token.Position) (*logic.Term, jumpState) {
	h, ok := heapOf(s)
	if !ok || v.elem == nil {
		r.stop(unsupported(at, "a position of a sequence without a heap store"))
		return nil, s
	}
	b := r.logic()
	loc, facts, err := HeapSliceElement(b, v.array, v.offset, i, v.length, v.elem, at)
	if err != nil {
		r.stop(err)
		return nil, s
	}
	for _, f := range facts {
		s = s.knowing(termBool(f))
	}
	value, readFacts, held, ok := h.Read(loc)
	if !ok {
		r.stop(unsupported(at, "a position of a sequence whose cell no chunk can hold"))
		return nil, s
	}
	s, ok = heapCheck(r, s, collLoadError, at, held)
	if !ok || r.err != nil {
		r.stop(unsupported(at, "a position of a sequence read without permission"))
		return nil, s
	}
	// result[i] === v, and the read's facts under their conditions.
	s = s.knowing(termBool(b.Eq(b.SeqAt(seq, i), value)))
	for _, f := range readFacts {
		s = s.knowing(termBool(f))
	}
	return value, s
}

// collArrayToSeq lowers seq(a) for an array in memory: the sequence of its
// n cells, each read through the store. n is the array's length.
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
