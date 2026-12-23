package front

// Slices, and arrays in memory. Upstream: SliceEncoding.scala,
// library/slices/SlicesImpl.scala and arrays/SharedArrayComponentImpl.scala.
//
// A slice value is one term of the sort Slice, with four functions: its array
// (a reference), offset, length and capacity; and smake, which makes a slice
// of those. A slice that is written down is known by its parts as well, so
// most queries never see the functions. Two slices are equal when their terms
// are, as in Gobra, where smake of the parts of s is s.
//
// The store has no quantified permission yet. So make and literals have a
// chunk for each element, up to heapMaxCells, and more is refused.
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

import (
	"go/ast"
	"go/token"
	"math/big"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// heapMaxCells bounds the cells of one place. The facts of a store grow with
// the square of its chunks.
const heapMaxCells = 32

func heapSliceSort() *logic.Sort { return logic.Opaque("Slice") }

// heapSlicePart is sarray, soffset, slen or scap.
func heapSlicePart(b *logic.Builder, name string, out *logic.Sort) *logic.Func {
	return b.Func("heap:slice:"+name, []*logic.Sort{heapSliceSort()}, out)
}

func heapSmake(b *logic.Builder, array HeapRef, offset, length, capacity *logic.Term) *logic.Term {
	f := b.Func("heap:slice:make", []*logic.Sort{heapRefSort(), logic.IntSort(), logic.IntSort(), logic.IntSort()}, heapSliceSort())
	return b.Apply(f, array.t, offset, length, capacity)
}

// heapAlenName is the function of heapAlen. thUntyped looks for it.
const heapAlenName = "heap:alen"

// heapAlen is the length of the array in memory at ref, a term. An array of
// type [n]T has the length n or is the nil array, whose length is 1
// (SharedArrayComponentImpl.scala: emb and arrayNil).
func heapAlen(b *logic.Builder, ref HeapRef) *logic.Term {
	return b.Apply(b.Func(heapAlenName, []*logic.Sort{heapRefSort()}, logic.IntSort()), ref.t)
}

// heapArrayFacts are true of the array of type [n]T at ref.
func heapArrayFacts(b *logic.Builder, ref HeapRef, n *big.Int) []*logic.Term {
	null := HeapNilRef(b)
	return []*logic.Term{
		b.Eq(heapAlen(b, null), b.Int(1)),
		b.Or(b.Eq(ref.t, null.t), b.Eq(heapAlen(b, ref), b.BigInt(n))),
	}
}

// heapSliceOf is the slice that the term t is, by its parts, with the axioms
// of SlicesImpl.scala for t.
func heapSliceOf(r *jumpRun, t *logic.Term, elem *logic.Sort) heapSlice {
	b := r.logic()
	v := heapSlice{
		t:        t,
		array:    HeapRef{t: b.Apply(heapSlicePart(b, "array", heapRefSort()), t)},
		offset:   b.Apply(heapSlicePart(b, "offset", logic.IntSort()), t),
		length:   b.Apply(heapSlicePart(b, "len", logic.IntSort()), t),
		capacity: b.Apply(heapSlicePart(b, "cap", logic.IntSort()), t),
		elem:     elem,
	}
	r.always(
		b.Le(b.Int(0), v.offset),
		b.Le(b.Int(0), v.length),
		b.Le(v.length, v.capacity),
		b.Le(b.Add(v.offset, v.capacity), heapAlen(b, v.array)),
		b.Eq(heapAlen(b, HeapNilRef(b)), b.Int(1)),
		b.Eq(heapSmake(b, v.array, v.offset, v.length, v.capacity), t),
	)
	return v
}

// heapSliceMade is the slice with the given parts. What smake says of its
// parts holds only for parts that a slice can have: said outright it would
// contradict the axioms on a path where, say, the length is negative.
func heapSliceMade(r *jumpRun, array HeapRef, offset, length, capacity *logic.Term, elem *logic.Sort) heapSlice {
	b := r.logic()
	t := heapSmake(b, array, offset, length, capacity)
	proper := b.And(b.Le(b.Int(0), offset), b.Le(b.Int(0), length), b.Le(length, capacity),
		b.Le(b.Add(offset, capacity), heapAlen(b, array)))
	r.always(
		b.Eq(heapAlen(b, HeapNilRef(b)), b.Int(1)),
		b.Implies(proper, b.And(
			b.Eq(b.Apply(heapSlicePart(b, "array", heapRefSort()), t), array.t),
			b.Eq(b.Apply(heapSlicePart(b, "offset", logic.IntSort()), t), offset),
			b.Eq(b.Apply(heapSlicePart(b, "len", logic.IntSort()), t), length),
			b.Eq(b.Apply(heapSlicePart(b, "cap", logic.IntSort()), t), capacity))),
	)
	return heapSlice{t: t, array: array, offset: offset, length: length, capacity: capacity, elem: elem}
}

// heapNilSlice is the nil slice: of the nil array, with every number 0
// (SliceEncoding.scala, nilSlice).
func heapNilSlice(r *jumpRun, elem *logic.Sort) heapSlice {
	b := r.logic()
	return heapSliceMade(r, HeapNilRef(b), b.Int(0), b.Int(0), b.Int(0), elem)
}

func heapZeroSlice(r *jumpRun, t *feType) any {
	return heapNilSlice(r, heapElemSort(r, feUnder(t).Elem, token.NoPos))
}

func heapFreshSlice(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState) {
	elem := heapElemSort(r, feUnder(t).Elem, token.NoPos)
	return heapSliceOf(r, r.logic().Fresh("heap:slice", heapSliceSort()), elem), s
}

// heapSliceValue is the value of e as a slice of this lane.
func heapSliceValue(r *jumpRun, e ast.Expr, s jumpState) (heapSlice, bool) {
	v, ok := r.value(e, s).(heapSlice)
	if !ok {
		heapRefuse(r, e.Pos(), "%s is not a slice that this lane made", feExprStem(e))
	}
	return v, ok && r.err == nil
}

// heapLenCap is len and cap of a slice or of a pointer to an array.
func heapLenCap(r *jumpRun, e ast.Expr, s jumpState) any {
	x := e.(*ast.CallExpr)
	if len(x.Args) != 1 {
		heapRefuse(r, e.Pos(), "len or cap of %d arguments", len(x.Args))
		return sliceNum(0)
	}
	if t := feSingle(feTypeOf(r, x.Args[0])); !feBad(t) && feIsPointer(feUnder(t)) {
		ref, facts, base, ok := heapBase(r, x.Args[0], s)
		if !ok || base.Kind != "array" || base.Len == nil {
			heapRefuse(r, e.Pos(), "len or cap through a pointer to no array")
			return sliceNum(0)
		}
		r.always(append(facts, heapArrayFacts(r.logic(), ref, base.Len)...)...)
		return r.termInt(heapAlen(r.logic(), ref))
	}
	v, ok := heapSliceValue(r, x.Args[0], s)
	if !ok {
		return sliceNum(0)
	}
	if feExprStem(e) == "call:cap" {
		return r.termInt(v.capacity)
	}
	return r.termInt(v.length)
}

// heapSliceExpr is x[i:j] and x[i:j:k] for a slice, an array in memory or a
// pointer to one. The precondition of Gobra's function is one assertion,
// 0 <= i <= j <= k <= cap(x), and its failure is a failed precondition
// wherever the expression stands. j is len(x) when it is left out, and k is
// cap(x).
func heapSliceExpr(r *jumpRun, e ast.Expr, s jumpState) any {
	x := e.(*ast.SliceExpr)
	b := r.logic()
	t := feSingle(feTypeOf(r, x.X))
	if feBad(t) {
		heapRefuse(r, e.Pos(), "a slice of what was not checked")
		return sliceNum(0)
	}
	var base heapSlice
	switch u := feUnder(t); u.Kind {
	case "slice", "ghostslice":
		v, ok := heapSliceValue(r, x.X, s)
		if !ok {
			return sliceNum(0)
		}
		base = v
	default:
		ref, facts, a, ok := heapBase(r, x.X, s)
		if !ok {
			return sliceNum(0)
		}
		if a.Kind != "array" || a.Len == nil {
			heapRefuse(r, e.Pos(), "a slice of a %s", a.Kind)
			return sliceNum(0)
		}
		r.always(append(facts, heapArrayFacts(b, ref, a.Len)...)...)
		n := heapAlen(b, ref)
		base = heapSlice{array: ref, offset: b.Int(0), length: n, capacity: n, elem: heapElemSort(r, a.Elem, x.Pos())}
	}
	low, high, limit := b.Int(0), base.length, base.capacity
	for _, bound := range []struct {
		e  ast.Expr
		to **logic.Term
	}{{x.Low, &low}, {x.High, &high}, {x.Max, &limit}} {
		if bound.e != nil {
			*bound.to = heapTerm(r, bound.e, s)
		}
	}
	if r.err != nil {
		return sliceNum(0)
	}
	proper := b.And(b.Le(b.Int(0), low), b.Le(low, high), b.Le(high, limit), b.Le(limit, base.capacity))
	if _, ok := heapCheck(r, s, failure("precondition_error", "assertion_error"), pos(r, e.Pos()), proper); !ok {
		return sliceNum(0)
	}
	return heapSliceMade(r, base.array, b.Add(base.offset, low), b.Sub(high, low), b.Sub(limit, low), base.elem)
}

// heapSliceEq is s == t. In Go one of them is nil; ghost code compares any.
func heapSliceEq(r *jumpRun, e ast.Expr, s jumpState) any {
	x := e.(*ast.BinaryExpr)
	v, ok := heapSliceValue(r, x.X, s)
	if !ok {
		return sliceFalse
	}
	w, ok := heapSliceValue(r, x.Y, s)
	if !ok {
		return sliceFalse
	}
	eq := r.logic().Eq(v.t, w.t)
	if x.Op == token.NEQ {
		eq = r.logic().Not(eq)
	}
	return termBool(eq)
}

// heapUnknown stands in the values of heapAllocate for content that nothing
// is known of.
type heapUnknown struct{}

// heapGiven is the value for the cell at path. An entry for a whole element,
// "[i]", may be heapUnknown for all of its cells.
func heapGiven(values map[string]any, path string) (v any, given bool) {
	if v, given = values[path]; given {
		return v, true
	}
	if end := strings.IndexByte(path, ']'); end >= 0 {
		if v, given = values[path[:end+1]]; given {
			_, given = v.(heapUnknown)
		}
	}
	return v, given
}

// heapMakeSlice is make([]T, n) and make([]T, n, c), for numbers known here:
// the cells of a new array of length c. Gobra says of the elements up to n
// that they are zero, and nothing of the others.
func heapMakeSlice(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState) {
	x := e.(*ast.CallExpr)
	if len(x.Args) < 2 || len(x.Args) > 3 {
		heapRefuse(r, e.Pos(), "make of a slice with %d arguments", len(x.Args))
		return sliceNum(0), s
	}
	t := feTypeOf(r, x.Args[0])
	length, capacity := feConstOf(r, x.Args[1]), feConstOf(r, x.Args[len(x.Args)-1])
	if feBad(t) || length == nil || capacity == nil {
		heapRefuse(r, e.Pos(), "make of a length that is not a constant needs permission for every index")
		return sliceNum(0), s
	}
	if length.Sign() < 0 || length.Cmp(capacity) > 0 {
		heapRefuse(r, e.Pos(), "make of length %s and capacity %s", length, capacity)
		return sliceNum(0), s
	}
	if capacity.Cmp(big.NewInt(heapMaxCells)) > 0 {
		heapRefuse(r, e.Pos(), "make of more than %d elements", heapMaxCells)
		return sliceNum(0), s
	}
	values := map[string]any{}
	for i := length.Int64(); i < capacity.Int64(); i++ {
		values[heapIndexPath("", i)] = heapUnknown{}
	}
	ref, s := heapNewArray(r, feUnder(t).Elem, capacity, values, s, e.Pos())
	if r.err != nil {
		return sliceNum(0), s
	}
	b := r.logic()
	return heapSliceMade(r, ref, b.Int(0), b.BigInt(length), b.BigInt(capacity), heapElemSort(r, feUnder(t).Elem, e.Pos())), s
}

// heapSliceLit is []T{..}: an array of type [n]T in memory, sliced from 0 to n
// (SliceEncoding.scala:216-233). The capacity is the length of that array,
// which is n because the array is not nil; both are said, so that also a
// literal without elements is not the nil slice (PROOFS2.md, P16 and P17).
func heapSliceLit(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState) {
	lit := e.(*ast.CompositeLit)
	t := feTypeOf(r, lit)
	if feBad(t) {
		heapRefuse(r, e.Pos(), "a literal that was not checked")
		return sliceNum(0), s
	}
	elem, values := feUnder(t).Elem, map[string]any{}
	n, ok := heapElements(r, lit, elem, s, values)
	if !ok {
		return sliceNum(0), s
	}
	ref, s := heapNewArray(r, elem, big.NewInt(n), values, s, e.Pos())
	if r.err != nil {
		return sliceNum(0), s
	}
	heapNotNil(r, ref, &feType{Kind: "array", Elem: elem, Len: big.NewInt(n)})
	b := r.logic()
	return heapSliceMade(r, ref, b.Int(0), b.Int(n), heapAlen(b, ref), heapElemSort(r, elem, e.Pos())), s
}

// heapNewArray allocates an array of type [n]T for make or a literal.
func heapNewArray(r *jumpRun, elem *feType, n *big.Int, values map[string]any, s jumpState, p token.Pos) (HeapRef, jumpState) {
	v, s := heapAllocate(r, &feType{Kind: "array", Elem: elem, Len: n}, values, s, p)
	if r.err == nil {
		r.always(heapArrayFacts(r.logic(), v.ref, n)...)
	}
	return v.ref, s
}

func heapIndexPath(path string, i int64) string { return path + "[" + strconv.FormatInt(i, 10) + "]" }

// heapElements reads the elements of a slice literal into out, by
// heapLeaf.path, and gives the length that the literal needs. An element
// without a key has its position in the literal as its index in Gobra
// (keyElementIndices, Assignability.scala:347), and one more than the element
// before it in Go. Where they differ the literal is refused.
func heapElements(r *jumpRun, lit *ast.CompositeLit, elem *feType, s jumpState, out map[string]any) (n int64, ok bool) {
	next, given := int64(0), map[int64]bool{} // next is the index in Go
	for p, el := range lit.Elts {
		i := int64(p)
		if kv, is := el.(*ast.KeyValueExpr); is {
			k := feConstOf(r, kv.Key)
			if k == nil || k.Sign() < 0 || !k.IsInt64() {
				heapRefuse(r, kv.Key.Pos(), "an index in a literal that is not a constant")
				return 0, false
			}
			i, el = k.Int64(), kv.Value
		} else if i != next {
			heapRefuse(r, el.Pos(), "an element after one with a key, where Gobra and Go differ")
			return 0, false
		}
		if i >= heapMaxCells {
			heapRefuse(r, el.Pos(), "a literal of more than %d elements", heapMaxCells)
			return 0, false
		}
		if given[i] {
			heapRefuse(r, el.Pos(), "the index %d twice in a literal", i)
			return 0, false
		}
		given[i] = true
		if !heapInitial(r, el, elem, heapIndexPath("", i), s, out) {
			return 0, false
		}
		next = i + 1
		n = max(n, next)
	}
	return n, true
}
