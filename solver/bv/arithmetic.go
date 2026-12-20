package bv

import "math/big"

func (c *circuit) fill(n int, x lit) []lit {
	out := make([]lit, n)
	for i := range out {
		out[i] = x
	}
	return out
}

func (c *circuit) extend(a []lit, n int, signed bool) []lit {
	if n <= len(a) {
		return a[:n]
	}
	extra := -c.yes
	if signed {
		extra = a[len(a)-1]
	}
	out := c.fill(n, extra)
	copy(out, a)
	return out
}

func (c *circuit) equal(a, b []lit) lit {
	y := c.yes
	for i, x := range a {
		y = c.and(y, -c.xor(x, b[i]))
	}
	return y
}

func (c *circuit) less(a, b []lit, signed bool) lit {
	y := -c.yes
	for i, x := range a {
		z := b[i]
		if signed && i == len(a)-1 {
			x, z = -x, -z
		}
		y = c.or(c.and(-x, z), c.and(-c.xor(x, z), y))
	}
	return y
}

func (c *circuit) add(a, b []lit, subtract bool) []lit {
	carry := -c.yes
	if subtract {
		carry = c.yes
	}
	y := make([]lit, len(a))
	for i, x := range a {
		z := b[i]
		if subtract {
			z = -z
		}
		p := c.xor(x, z)
		y[i] = c.xor(p, carry)
		carry = c.or(c.and(x, z), c.and(p, carry))
	}
	return y
}

func (c *circuit) multiply(a, b []lit) []lit {
	out := c.fill(len(a), -c.yes)
	for shift, x := range b {
		if c.err != nil {
			break
		}
		if x == -c.yes {
			continue
		}
		row := make([]lit, len(a)-shift)
		for i := range row {
			row[i] = c.and(x, a[i])
		}
		copy(out[shift:], c.add(out[shift:], row, false))
	}
	return out
}

// fits round-trips the candidate value through the desired type. An extra
// sign bit in the common representation distinguishes signed negatives
// from equally wide unsigned positives.
func (c *circuit) fits(a []lit, signed bool, width int, targetSigned bool) lit {
	n := max(len(a), width) + 1
	truncated := c.extend(a, width, signed)
	return c.equal(c.extend(a, n, signed), c.extend(truncated, n, targetSigned))
}

func (c *circuit) arithmetic(e *Expr, a, b []lit) []lit {
	arg := e.Args[0]
	w := len(a)
	signed := arg.Signed
	if e.Op == "mul" || e.Op == "mulfits" {
		return c.product(e, a, b)
	}
	wide := e.boolean()
	if wide {
		// Signed add/sub/neg fit within w+1 bits. Unsigned add fits as
		// unsigned at w+1, while unsigned sub/neg may mathematically
		// go negative and fit as *signed* at w+1.
		a = c.extend(a, w+1, signed)
		if b != nil {
			b = c.extend(b, w+1, signed)
		}
	}
	if b == nil {
		a, b = c.fill(len(a), -c.yes), a
	}
	add := e.Op == "add" || e.Op == "addfits"
	y := c.add(a, b, !add)
	if wide {
		return []lit{c.fits(y, signed || !add, w, signed)}
	}
	return y
}

func (c *circuit) product(e *Expr, a, b []lit) []lit {
	arg, other := e.Args[0], e.Args[1]
	if arg.Op == "const" || other.Op != "const" && litOrder(b, a) {
		a, b = b, a
		arg, other = other, arg
	}
	if e.Op == "mulfits" {
		if other.Op == "const" {
			return []lit{c.fitsConstantProduct(a, other)}
		}
		w := len(a)
		full := c.multiply(c.extend(a, 2*w, arg.Signed), c.extend(b, 2*w, arg.Signed))
		return []lit{c.fits(full, arg.Signed, w, arg.Signed)}
	}
	y := c.multiply(a, b)
	if other.Op == "const" {
		// These redundant mathematical identities hold when the product
		// fits. In particular they avoid a costly proof of positivity via
		// only the low-level multiplier's gates.
		fits := c.fitsConstantProduct(a, other)
		zero := c.fill(len(y), -c.yes)
		isZero := c.equal(y, zero)
		wantZero := c.equal(a, zero)
		if other.Bits == 0 {
			wantZero = c.yes
		}
		c.clause(-fits, -c.xor(isZero, wantZero))
		if arg.Signed {
			wantNegative := c.and(-wantZero, c.xor(a[len(a)-1], b[len(b)-1]))
			c.clause(-fits, -c.xor(y[len(y)-1], wantNegative))
		}
	}
	return y
}

func litOrder(a, b []lit) bool {
	for i := range a {
		if a[i] != b[i] {
			return a[i] < b[i]
		}
	}
	return false
}

// ceil(L / k) <= x <= floor(H / k) is equivalent to a product in [L,H]
// for positive k. For negative k, exchange and negate the bounds first.
// L <= 0 <= H makes truncation toward zero the required rounding at both ends.
func (c *circuit) fitsConstantProduct(a []lit, k *Expr) lit {
	if k.Bits == 0 {
		return c.yes
	}
	one := big.NewInt(1)
	mod := new(big.Int).Lsh(one, uint(k.Width))
	factor := new(big.Int).SetUint64(k.Bits)
	lo := new(big.Int)
	hi := new(big.Int).Sub(mod, one)
	if k.Signed {
		half := new(big.Int).Rsh(mod, 1)
		lo.Neg(half)
		hi.Sub(half, one)
		if factor.Cmp(half) >= 0 {
			factor.Sub(factor, mod).Neg(factor)
			lo, hi = hi.Neg(hi), lo.Neg(lo)
		}
	}
	lo.Quo(lo, factor)
	hi.Quo(hi, factor)
	// A positive bound can be one past the signed max when k == -1.
	if k.Signed {
		maxSigned := new(big.Int).Rsh(mod, 1)
		maxSigned.Sub(maxSigned, one)
		if hi.Cmp(maxSigned) > 0 {
			hi.Set(maxSigned)
		}
	}
	lo.Mod(lo, mod)
	hi.Mod(hi, mod)
	x := c.constant(k.Width, lo.Uint64())
	y := c.constant(k.Width, hi.Uint64())
	return c.and(-c.less(a, x, k.Signed), -c.less(y, a, k.Signed))
}
