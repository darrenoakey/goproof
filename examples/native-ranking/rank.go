// Package rank orders a pair of candidate scores.
package rank

// Order returns the two scores in descending order, preserving both scores.
//
// goproof:obligation RANK-PAIR
// @ ensures high >= low
// @ ensures (high == a && low == b) || (high == b && low == a)
func Order(a, b int32) (high, low int32) {
	if a >= b {
		return a, b
	}
	return b, a
}
