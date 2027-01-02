// JDK 21 Double.toString's exact decimal-selection law, shared with the
// already translated Gobra lexer and binary64 parser. Source-only scoped
// equality prerequisite and exact shared parser/JSON display.
package frontend

import (
	"math"
	"math/big"
	"strconv"
	"strings"
)

// ParsedHexFloatDisplay implements both stages of the JDK 21 contract.
// The selected decimal is normalized (positive magnitude coefficient not
// divisible by ten), and the notation uses its decimal exponent, not a
// second approximate test against the input's binary magnitude.
func ParsedHexFloatDisplay(value float64) string {
	if math.IsNaN(value) {
		return "NaN"
	}
	sign := ""
	if math.Signbit(value) {
		sign = "-"
	}
	if math.IsInf(value, 0) {
		return sign + "Infinity"
	}
	if value == 0 {
		return sign + "0.0"
	}
	coefficient, power, certified := jdk21Binary64Decimal(value)
	if !certified {
		// Every finite nonzero binary64 has a unique JDK 21 decimal.
		// This is an internal law invariant, never a Go-format fallback.
		panic("JDK 21 binary64 decimal selection invariant failed")
	}
	if coefficient < 0 {
		coefficient = -coefficient
	}
	digits := strconv.FormatInt(coefficient, 10)
	e := len(digits) + power - 1
	switch {
	case e < -3 || e >= 7:
		fraction := digits[1:]
		if fraction == "" {
			fraction = "0"
		}
		return sign + digits[:1] + "." + fraction + "E" + strconv.Itoa(e)
	case e < 0:
		return sign + "0." + strings.Repeat("0", -e-1) + digits
	case power >= 0:
		return sign + digits + strings.Repeat("0", power) + ".0"
	default:
		point := len(digits) + power
		return sign + digits[:point] + "." + digits[point:]
	}
}

func parsedHexFloatEqualityKey(n *PFloatLit) (parsedDecimalEqualityKey,bool) {
	if n==nil || n.Lit==nil || n.Lit.IsInf() {
		return parsedDecimalEqualityKey{},false
	}
	token,ok:=n.ParsedFloatLiteralToken()
	if !ok || len(token)>parsedDecimalEqualityMaxToken ||
		len(n.decimalText)==0 || len(n.decimalText)>parsedDecimalEqualityMaxToken+32 {
		return parsedDecimalEqualityKey{},false
	}
	bits,admitted,finite:=RoundParsedHexFloat64Bits(token)
	if !admitted || !finite {return parsedDecimalEqualityKey{},false}
	x:=math.Float64frombits(bits)
	// This is the exact JDK 21 decimal selected by the current parser.
	// Revalidate the retained projection and native numeric carrier before
	// deriving the independent scale-free equality key.
	text:=ParsedHexFloatDisplay(x)
	display,ok:=decimalEqualityParts(text)
	if !ok {return parsedDecimalEqualityKey{},false}
	retained,ok:=decimalEqualityParts(n.decimalText)
	if !ok || display!=retained {return parsedDecimalEqualityKey{},false}
	projected,_,err:=big.ParseFloat(text,10,uint(max(128,4*len(text))),big.ToNearestEven)
	if err!=nil || projected.IsInf(){return parsedDecimalEqualityKey{},false}
	if projected.Sign()==0 {
		projected.SetInt64(0)
	}
	if projected.Cmp(n.Lit)!=0 || projected.Prec()!=n.Lit.Prec() ||
		projected.Mode()!=n.Lit.Mode() || projected.Signbit()!=n.Lit.Signbit() {
		return parsedDecimalEqualityKey{},false
	}
	coefficient,power,certified:=jdk21Binary64Decimal(x)
	if !certified {return parsedDecimalEqualityKey{},false}
	if coefficient==0 {return parsedDecimalEqualityKey{significant:"0"},true}
	negative:=coefficient<0
	if negative {coefficient=-coefficient}
	return parsedDecimalEqualityKey{negative:negative,significant:strconv.FormatInt(coefficient,10),power:int64(power)},true
}

// Decimal literals retain the exact textual coefficient; hexadecimal literals
// first round to binary64 as in ParseTreeTranslator.scala, then select the
// exact JDK21 decimal whose length is bounded by 17 (DECIMAL128 does not
// round it). Both use the same scale-independent BigDecimal equality key.
// Unsupported provenance or grammar is not a semantic false result.
func parsedSourceFloatEqualityKey(n *PFloatLit) (parsedDecimalEqualityKey,bool) {
	if n==nil {return parsedDecimalEqualityKey{},false}
	if n.parsedWitness!=nil {return n.sourceFloatWitnessKey()}
	token,ok:=n.ParsedFloatLiteralToken()
	if !ok {return parsedDecimalEqualityKey{},false}
	if strings.HasPrefix(token,"0x") || strings.HasPrefix(token,"0X") {
		return parsedHexFloatEqualityKey(n)
	}
	return parsedFloatDecimalEqualityKey(n)
}

func EqualParsedSourceFloatLiterals(left,right *PFloatLit) (equal,supported bool) {
	l,ok:=parsedSourceFloatEqualityKey(left)
	if !ok {return false,false}
	r,ok:=parsedSourceFloatEqualityKey(right)
	if !ok {return false,false}
	return l==r,true
}

type jdk21DecimalChoice struct {
	coefficient int64
	exponent int
	distance *big.Rat
	ambiguous bool
}

func (c *jdk21DecimalChoice) consider(m, step *big.Rat, coeff int64, exp int) {
	x := new(big.Rat).Mul(big.NewRat(coeff, 1), step)
	distance := new(big.Rat).Abs(new(big.Rat).Sub(x, m))
	cmp := -1
	if c.distance != nil {
		cmp = distance.Cmp(c.distance)
	}
	switch {
	case cmp < 0 || cmp == 0 && coeff%2 == 0 && c.coefficient%2 != 0:
		*c = jdk21DecimalChoice{coefficient:coeff, exponent:exp, distance:distance}
	case cmp == 0 && coeff%2 == c.coefficient%2 &&
		(coeff != c.coefficient || exp != c.exponent):
		c.ambiguous = true // Fail closed if the documented unique winner is absent.
	}
}

func jdk21Binary64Decimal(x float64) (coefficient int64, exponent int, certified bool) {
	bits := math.Float64bits(x)
	negative := bits>>63 != 0
	bits &= (uint64(1)<<63)-1
	const maxFiniteBits = uint64(0x7fefffffffffffff)
	if bits == 0 {
		return 0, 0, true // BigDecimal numerical zero has no negative sign.
	}
	if bits > maxFiniteBits {
		return 0, 0, false
	}
	m := new(big.Rat).SetFloat64(math.Float64frombits(bits))
	before := new(big.Rat).SetFloat64(math.Float64frombits(bits-1))
	var after *big.Rat
	if bits == maxFiniteBits {
		// Virtual finite successor: the overflow threshold is its midpoint
		// with MAX_VALUE, with that tie excluded (MAX_VALUE is odd).
		after = new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), 1024))
	} else {
		after = new(big.Rat).SetFloat64(math.Float64frombits(bits+1))
	}
	lower := new(big.Rat).Mul(new(big.Rat).Add(before,m),big.NewRat(1,2))
	upper := new(big.Rat).Mul(new(big.Rat).Add(m,after),big.NewRat(1,2))
	includeMidpoints := bits%2 == 0
	// Find decade of m by exact comparisons. A binary64 rounding interval is
	// contained in [m/2,3m/2], so only this and the adjacent decades can occur.
	a,b := -324,309
	for b-a > 1 {
		mid := a+(b-a)/2
		if m.Cmp(jdk21Pow10(mid)) >= 0 {
			a = mid
		} else {
			b = mid
		}
	}
	var best jdk21DecimalChoice
	for digits := 1; digits <= 17; digits++ {
		for decade := a-1; decade <= a+1; decade++ {
			exp := decade-digits+1
			step := jdk21Pow10(exp)
			jdk21ConsiderGrid(&best,m,lower,upper,step,digits,exp,includeMidpoints)
		}
		// When the minimum is one digit, both lengths one and two stay
		// in the selection set. Otherwise stop at the first nonempty length.
		if digits >= 2 && best.distance != nil {
			if best.ambiguous {
				return 0,0,false
			}
			if negative {
				best.coefficient = -best.coefficient
			}
			return best.coefficient,best.exponent,true
		}
	}
	return 0,0,false
}

func jdk21Pow10(exp int) *big.Rat {
	abs := exp
	if abs < 0 {
		abs = -abs
	}
	z := new(big.Int).Exp(big.NewInt(10),big.NewInt(int64(abs)),nil)
	if exp < 0 {
		return new(big.Rat).SetFrac(big.NewInt(1),z)
	}
	return new(big.Rat).SetInt(z)
}

func jdk21ConsiderGrid(best *jdk21DecimalChoice, m, lower, upper, step *big.Rat, digits, exp int, inclusive bool) {
	lo := new(big.Rat).Quo(lower,step)
	hi := new(big.Rat).Quo(upper,step)
	minimum := new(big.Int).Quo(lo.Num(),lo.Denom())
	if !lo.IsInt() || !inclusive {
		minimum.Add(minimum,big.NewInt(1))
	}
	maximum := new(big.Int).Quo(hi.Num(),hi.Denom())
	if hi.IsInt() && !inclusive {
		maximum.Sub(maximum,big.NewInt(1))
	}
	minDigits := jdk21Pow10(digits-1).Num()
	maxDigits := new(big.Int).Sub(jdk21Pow10(digits).Num(),big.NewInt(1))
	if minimum.Cmp(minDigits) < 0 {
		minimum.Set(minDigits)
	}
	if maximum.Cmp(maxDigits) > 0 {
		maximum.Set(maxDigits)
	}
	if minimum.Cmp(maximum) > 0 {
		return
	}
	loInt,hiInt := minimum.Int64(),maximum.Int64() // clipped to at most 17 digits
	target := new(big.Rat).Quo(m,step)
	floor := new(big.Int).Quo(target.Num(),target.Denom())
	if floor.Cmp(minimum) < 0 {
		floor.Set(minimum)
	} else if floor.Cmp(maximum) > 0 {
		floor.Set(maximum)
	}
	center := floor.Int64()
	// On each side of m choose the closest allowed integer. At most one
	// skipped multiple of ten separates either side from an allowed integer.
	for coeff := center-1; coeff <= center+2; coeff++ {
		if coeff >= loInt && coeff <= hiInt && coeff%10 != 0 {
			best.consider(m,step,coeff,exp)
		}
	}
}
