package snapshot

// @ ensures r == old(x)
func Bad(x bool) (r bool) {
	x = !x
	return x
}
