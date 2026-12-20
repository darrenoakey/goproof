package bv

func (c *circuit) choose(cond lit, a, b []lit) []lit {
	switch cond {
	case c.yes:
		return a
	case -c.yes:
		return b
	}
	out := make([]lit, len(a))
	for i, x := range a {
		if x == b[i] {
			out[i] = x
		} else {
			out[i] = c.or(c.and(cond, x), c.and(-cond, b[i]))
		}
	}
	return out
}

func (c *circuit) divfits(a, b []lit, signed bool) lit {
	w := len(a)
	nonzero := -c.equal(b, c.fill(w, -c.yes))
	if !signed {
		return nonzero
	}
	min := c.constant(w, uint64(1)<<(w-1))
	minusOne := c.fill(w, c.yes)
	return c.and(nonzero, -c.and(c.equal(a, min), c.equal(b, minusOne)))
}

// divmod divides unsigned magnitudes by restoring division, then reapplies
// signs independently. The remainder has the dividend sign, and the minimum
// signed value still has a representable *unsigned* magnitude. A zero divisor
// has an explicit result (zero) in this total logic; source languages normally
// reject that case with a separate goal.
func (c *circuit) divmod(a, b []lit, signed bool) ([]lit, []lit) {
	w := len(a)
	zero := c.fill(w, -c.yes)
	divisorZero := c.equal(b, zero)
	if divisorZero == c.yes {
		return zero, zero
	}
	signA, signB := -c.yes, -c.yes
	if signed {
		signA, signB = a[w-1], b[w-1]
		a = c.choose(signA, c.add(zero, a, true), a)
		b = c.choose(signB, c.add(zero, b, true), b)
	}
	q := c.fill(w, -c.yes)
	r := c.fill(w+1, -c.yes)
	bWide := c.extend(b, w+1, false)
	for i := w - 1; i >= 0; i-- {
		if c.err != nil {
			return zero, zero
		}
		shift := make([]lit, w+1)
		copy(shift[1:], r)
		shift[0] = a[i]
		q[i] = -c.less(shift, bWide, false)
		r = c.choose(q[i], c.add(shift, bWide, true), shift)
	}
	r = r[:w]
	if signed {
		q = c.choose(c.xor(signA, signB), c.add(zero, q, true), q)
		r = c.choose(signA, c.add(zero, r, true), r)
	}
	return c.choose(divisorZero, zero, q), c.choose(divisorZero, zero, r)
}
