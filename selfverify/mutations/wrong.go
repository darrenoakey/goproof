// Package mutations holds deliberately wrong versions of the arity and index
// obligations. Each function carries the CORRECT obligation's contract, so a
// wrong body violates it and the verifier must produce a counterexample.
// Proving any function here is a soundness failure of the verifier.
package mutations

// ResultArityWrong treats two results as a single result, so it violates
// ARITY-1's `n > 1 ==> kind == 2`.
//
// goproof:obligation ARITY-1-WRONG
// @ ensures n == 0 ==> kind == 0
// @ ensures n == 1 ==> kind == 1
// @ ensures n > 1 ==> kind == 2
// @ ensures n < 0 ==> kind == 2
func ResultArityWrong(n int) (kind int) {
	if n == 0 {
		kind = 0
	} else {
		kind = 1
	}
	return kind
}

// MayReadResultWrong allows reading the result of a void call, so it
// violates ARITY-2's `kind != 1 ==> !ok`.
//
// goproof:obligation ARITY-2-WRONG
// @ ensures kind == 1 ==> ok
// @ ensures kind != 1 ==> !ok
func MayReadResultWrong(kind int) (ok bool) {
	ok = kind == 0 || kind == 1
	return ok
}

// InBoundsWrong uses `<=` at the upper bound, admitting index lo+n, so it
// violates INDEX-1's `ok ==> k-lo < n`.
//
// goproof:obligation INDEX-1-WRONG
// @ requires 0 <= lo && 0 <= n && lo+n <= 9223372036854775807
// @ ensures ok ==> lo <= k && k-lo < n
// @ ensures (lo <= k && k-lo < n) ==> ok
func InBoundsWrong(k, lo, n int) (ok bool) {
	ok = lo <= k && k-lo <= n
	return ok
}

// CellForWrong fabricates a cell for an out-of-range index, so it violates
// INDEX-2's `!ok ==> k < 0 || k >= length`.
//
// goproof:obligation INDEX-2-WRONG
// @ ensures ok ==> 0 <= k && k < length
// @ ensures !ok ==> k < 0 || k >= length
func CellForWrong(k, length int) (ok bool) {
	ok = true
	return ok
}

// BindVoidWrong claims a void call can bind a define, so it violates
// VOID-1's `!hasResult ==> !bindable`.
//
// goproof:obligation VOID-1-WRONG
// @ ensures hasResult ==> bindable
// @ ensures !hasResult ==> !bindable
func BindVoidWrong(hasResult bool) (bindable bool) {
	bindable = true
	return bindable
}
