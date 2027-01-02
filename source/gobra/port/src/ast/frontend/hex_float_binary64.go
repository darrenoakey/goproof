// Pinned Gobra/GoLexer hexadecimal FLOAT_LIT and binary64 conversion.
package frontend

// Constant-workspace lexing and OpenJDK 21 nearest-even hex conversion. Length can
// be any feasible Go string length; the integer-limit check only protects
// accounting on strings larger than one exabyte, not a policy token cap.
func RoundParsedHexFloat64Bits(token string) (bits uint64, admitted, finite bool) {
	marker, ok := jdk21HexTokenExponent(token)
	if !ok {
		return 0, false, false
	}
	bits, finite = roundAnchoredHexFloat64Bits(token, marker)
	return bits, true, finite
}

func roundAnchoredHexFloat64Bits(token string, marker int) (uint64, bool) {
	const maxInt64 = int64(1<<63 - 1)
	size := int64(len(token))
	if size > (maxInt64-4096)/8 {
		return 0, false
	}
	var head uint64
	var width, fractionalDigits int64
	headBits := 0
	sticky, afterPoint := false, false
	for i := 2; i < marker; i++ {
		ch := token[i]
		switch ch {
		case '_':
			continue
		case '.':
			afterPoint = true
			continue
		}
		var nibble byte
		switch {
		case ch <= '9':
			nibble = ch-'0'
		case ch <= 'F':
			nibble = ch-'A'+10
		default:
			nibble = ch-'a'+10
		}
		if afterPoint {
			fractionalDigits++
		}
		for shift := 3; shift >= 0; shift-- {
			bit := (nibble >> shift) & 1
			if width == 0 && bit == 0 {
				continue
			}
			width++
			if headBits < 54 {
				head = head<<1 | uint64(bit)
				headBits++
			} else {
				sticky = sticky || bit != 0
			}
		}
	}
	if width == 0 {
		return 0, true
	}
	i := marker+1
	negativeExponent := token[i] == '-'
	if token[i] == '+' || negativeExponent {
		i++
	}
	// OpenJDK 21 FloatingDecimal parses the unsigned magnitude as a
	// signed Java int (even when the raw sign is minus). Overflow
	// saturates by raw sign before applying the mantissa adjustment.
	const rawMagnitudeLimit = int64(1<<31 - 1)
	var exp int64
	for ; i < len(token); i++ {
		if token[i] == '_' {
			continue
		}
		digit := int64(token[i]-'0')
		if exp > (rawMagnitudeLimit-digit)/10 {
			return 0, negativeExponent
		}
		exp = 10*exp+digit
	}
	if negativeExponent {
		exp = -exp
	}
	// Derive the hexadecimal-place shift from the original mantissa's
	// overall bit width and fractional digit count. OpenJDK computes the
	// factor of four in a 32-bit int before promotion to long. The
	// leading nibble's residual binary adjustment is added after.
	nibbleShift := ((width-1)/4-fractionalDigits)*4
	wrappedShift := int64(int32(nibbleShift))
	top := exp + wrappedShift + (width-1)%4
	if top < -1075 {
		return 0, true
	}
	if top > 1023 {
		return 0, false
	}
	keep := 53
	normal := top >= -1022
	if !normal {
		// Quantum 2^-1074. At top=-1075 retain zero bits; the
		// first bit and sticky distinguish below/exactly/above half.
		keep = int(top+1075)
	}
	var significand uint64
	if keep >= headBits {
		// If all 54 head bits were filled, keep<=53 makes this unreachable.
		significand = head << (keep-headBits)
	} else {
		discard := headBits-keep
		significand = head >> discard
		guard := head & (uint64(1)<<(discard-1)) != 0
		afterGuard := head & ((uint64(1)<<(discard-1))-1) != 0 || sticky
		if guard && (afterGuard || significand%2 != 0) {
			significand++
		}
	}
	if !normal {
		// The largest subnormal can round to min-normal, whose field
		// encoding is exactly the carry bit at position 52.
		return significand, true
	}
	if significand == 1<<53 {
		significand >>= 1
		top++
		if top > 1023 {
			return 0, false
		}
	}
	return uint64(top+1023)<<52 | significand&((uint64(1)<<52)-1), true
}

// Exact anchored pinned GoLexer.g4 hex fallback inherited by GobraLexer:
// 0[xX] ( (_? H)+ ('.' (_? H)*)? | '.' H (_? H)* )
//        [pP] [+-]? D (_? D)*
// In particular 0x_1._fp0 is admitted, but 0_x1p0 and 0x._1p0 are not.
func jdk21HexTokenExponent(t string) (int, bool) {
	if len(t) < 5 || t[0] != '0' || t[1] != 'x' && t[1] != 'X' {
		return 0, false
	}
	isHex := func(c byte) bool {
		return c >= '0' && c <= '9' || c >= 'a' && c <= 'f' || c >= 'A' && c <= 'F'
	}
	isDecimal := func(c byte) bool { return c >= '0' && c <= '9' }
	scan := func(i int, digit func(byte) bool, optionalLeadingUnderscore bool) (int, int) {
		count := 0
		for i < len(t) {
			if t[i] == '_' && (count > 0 || optionalLeadingUnderscore) &&
				i+1 < len(t) && digit(t[i+1]) {
				i++
			}
			if !digit(t[i]) {
				break
			}
			i++
			count++
		}
		return i, count
	}
	var i, n int
	if t[2] == '.' {
		i, n = scan(3, isHex, false)
		if n == 0 {
			return 0, false
		}
	} else {
		i, n = scan(2, isHex, true)
		if n == 0 {
			return 0, false
		}
		if i < len(t) && t[i] == '.' {
			i, _ = scan(i+1, isHex, true)
		}
	}
	if i >= len(t) || t[i] != 'p' && t[i] != 'P' {
		return 0, false
	}
	marker := i
	i++
	if i < len(t) && (t[i] == '+' || t[i] == '-') {
		i++
	}
	i, n = scan(i, isDecimal, false)
	return marker, n > 0 && i == len(t)
}
