// Package clamp is a deliberately wrong implementation: values above the
// range are clamped to lo instead of hi.
package clamp

// Clamp limits v to the closed range [lo, hi].
//
// goproof:obligation CLAMP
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
		return lo // bug: should be hi
	}
	return v
}
