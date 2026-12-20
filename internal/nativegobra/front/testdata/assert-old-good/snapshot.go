package snapshot

// @ ensures r == old((x))
func Keep(x bool, n int8) (r bool) {
	saved := x
	if y := n; y < 127 {
		n++
		//@ assert n == y + 1
	} else {
		// @ assert n == 127
	}
	// @ assert n < 127 ==> n + 1 > n
	{
		saved := !saved
		// @ assert saved != x
		x = !saved
	}
	x = !x
	// @ assert saved != x
	return saved
}
