// Package clamp is correct, but its function lost the obligation
// marker that goproof.spec.json expects, so nothing would be proved.
package clamp

// Clamp limits v to the closed range [lo, hi].
//
// @ requires lo <= hi
// @ ensures lo <= r && r <= hi
// @ ensures lo <= v && v <= hi ==> r == v
// @ ensures v < lo ==> r == lo
// @ ensures v > hi ==> r == hi
func Clamp(v, lo, hi int) (r int) {
	if v < lo {
		return lo
	}
	if v > hi {
		return hi
	}
	return v
}
