// Package arity states the result-arity and index properties that a call
// lowering must satisfy. It is a faithful predicate-level extraction of the
// verifier's own binding logic, not the lowering code itself.
package arity

// ResultArity classifies a call's result count: 0 void, 1 one result, 2
// unsupported (more than one result, or a negative count).
//
// goproof:obligation ARITY-1
// @ requires true
// @ ensures n == 0 ==> kind == 0
// @ ensures n == 1 ==> kind == 1
// @ ensures n > 1 ==> kind == 2
// @ ensures n < 0 ==> kind == 2
func ResultArity(n int) (kind int) {
	if n == 0 {
		kind = 0
	} else if n == 1 {
		kind = 1
	} else {
		kind = 2
	}
	return kind
}

// MayReadResult reports whether result slot zero may be read. Reading it for
// any other arity is the defect that caused a nil dereference.
//
// goproof:obligation ARITY-2
// @ ensures kind == 1 ==> ok
// @ ensures kind != 1 ==> !ok
func MayReadResult(kind int) (ok bool) {
	ok = kind == 1
	return ok
}

// ResultCellCount is the number of cells a result binding must create.
//
// goproof:obligation ARITY-3
// @ requires kind == 0 || kind == 1
// @ ensures kind == 0 ==> n == 0
// @ ensures kind == 1 && array ==> n == length
// @ ensures kind == 1 && !array ==> n == 1
func ResultCellCount(kind int, array bool, length int) (n int) {
	if kind == 0 {
		n = 0
	} else if array {
		n = length
	} else {
		n = 1
	}
	return n
}

// MoreThanOne is rejected, never partially bound.
//
// goproof:obligation ARITY-4
// @ ensures n > 1 ==> rejected
// @ ensures n <= 1 ==> !rejected
func MoreThanOne(n int) (rejected bool) {
	rejected = n > 1
	return rejected
}

// InBounds reports whether a constant index names a real cell of a region
// of n cells starting at lo.
//
// The region is required to lie within the non-negative int64 range. That is
// the real precondition for an array index, and it is what makes `k-lo`
// representable. Two earlier drafts were refuted by the verifier, and both
// refutations were correct findings against the spec, not the verifier:
//   1. `k < lo+n` overflows for large lo and n.
//   2. `k-lo` overflows when lo is very negative, even under an implication,
//      because evaluating the antecedent evaluates the subtraction.
//
// goproof:obligation INDEX-1
// @ requires 0 <= lo && 0 <= n && lo+n <= 9223372036854775807
// @ ensures ok ==> lo <= k && k-lo < n
// @ ensures (lo <= k && k-lo < n) ==> ok
func InBounds(k, lo, n int) (ok bool) {
	ok = lo <= k && k-lo < n
	return ok
}

// CellFor reports whether a constant index names a real cell of an array of
// the given length. It never fabricates a cell for a bad index.
//
// goproof:obligation INDEX-2
// @ ensures ok ==> 0 <= k && k < length
// @ ensures !ok ==> k < 0 || k >= length
func CellFor(k, length int) (ok bool) {
	ok = 0 <= k && k < length
	return ok
}

// BindDefineFromCall reports whether `x := f()` can bind x. A void callee
// has no value to bind.
//
// goproof:obligation VOID-1
// @ ensures hasResult ==> bindable
// @ ensures !hasResult ==> !bindable
func BindDefineFromCall(hasResult bool) (bindable bool) {
	bindable = hasResult
	return bindable
}
