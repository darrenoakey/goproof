package snapshot

// @ requires x == 127
// @ ensures r
func Boundary(x int8) (r bool) {
	// @ assert x + 1 > x
	return true
}
