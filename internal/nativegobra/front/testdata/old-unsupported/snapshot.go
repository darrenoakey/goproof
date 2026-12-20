package snapshot

// @ ensures r == old(!x)
func Refuse(x bool) (r bool) {
	return !x
}
