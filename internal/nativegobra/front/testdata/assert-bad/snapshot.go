package snapshot

// @ ensures r
func Bad(x bool) (r bool) {
	if x {
		x = false
		// @ assert x
	}
	return true
}
