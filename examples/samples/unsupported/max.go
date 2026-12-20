// Package max uses a generic function, which goproof does not support yet. It
// refuses the package instead of skipping the function.
package max

// Max returns the larger of a and b.
//
// goproof:obligation MAX
// @ ensures r == a || r == b
// @ ensures r >= a && r >= b
func Max[T int | int64](a, b T) (r T) {
	if a > b {
		return a
	}
	return b
}
