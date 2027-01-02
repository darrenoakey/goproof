// Source-only prerequisite for Gobra's PFloatLit Scala BigDecimal equality.
// This helper is not wired to the ordinary or scoped AST comparators.
package frontend

import (
    "math"
    "math/big"
    "regexp"
    "strconv"
    "strings"
)

// GobraLexer.g4 DECIMAL_FLOAT_LIT + GoLexer.g4 DECIMALS/EXPONENT.
// Surrounding-source lookarounds are irrelevant to an already isolated token.
var parsedDecimalEqualityToken = regexp.MustCompile(`\A(?:[0-9](?:_?[0-9])*(?:\.(?:[0-9](?:_?[0-9])*)?(?:[eE][+-]?[0-9](?:_?[0-9])*)?|[eE][+-]?[0-9](?:_?[0-9])*)|\.[0-9](?:_?[0-9])*(?:[eE][+-]?[0-9](?:_?[0-9])*)?)\z`)

// Retain the decimal coefficient and scale, not a binary approximation.
// The scale here is first checked against the JVM BigDecimal constructor's
// signed 32-bit scale; numeric equality then separately ignores scale.
type parsedDecimalParts struct {
    negative bool
    coefficient string
    scale int64
}

type parsedDecimalEqualityKey struct {
    negative bool
    significant string
    power int64
}

// The source domain already has a 4096-byte closure-proof token limit.
// Bound the independent parser-projection validation below as well: even
// the largest admitted decimal exponent cannot approach big.Float exponent
// overflow. The equality key itself constructs no powers of ten.
// These are the older externally constructed-node validation limits.
// Actual AST-owned parser witnesses take the unbounded structural key path;
// synthetic or inconsistent retained state remains explicitly unsupported.
const parsedDecimalEqualityMaxToken = 4096
const parsedDecimalEqualityMaxExponent = int64(1000000)

// text has already had the token grammar checked and separators removed,
// or is the retained decimal representation. Its exponent may differ from
// the original because BigDecimal.toString chooses an adjusted exponent.
func decimalEqualityParts(text string) (parsedDecimalParts, bool) {
    negative := strings.HasPrefix(text, "-")
    if negative || strings.HasPrefix(text, "+") {
        text = text[1:]
    }
    var exponent int64
    if i := strings.IndexAny(text, "eE"); i >= 0 {
        var err error
        exponent, err = strconv.ParseInt(text[i+1:], 10, 64)
        // The canonical display may adjust exponent by the coefficient length.
        if err != nil || exponent < -parsedDecimalEqualityMaxExponent-parsedDecimalEqualityMaxToken ||
            exponent > parsedDecimalEqualityMaxExponent+parsedDecimalEqualityMaxToken {
            return parsedDecimalParts{}, false
        }
        text = text[:i]
    }
    whole, fraction, _ := strings.Cut(text, ".")
    scale := int64(len(fraction)) - exponent
    if scale < math.MinInt32 || scale > math.MaxInt32 {
        return parsedDecimalParts{}, false
    }
    digits := whole + fraction
    if len(digits) == 0 {
        return parsedDecimalParts{}, false
    }
    for i := 0; i < len(digits); i++ {
        if digits[i] < '0' || digits[i] > '9' {
            return parsedDecimalParts{}, false
        }
    }
    coefficient := strings.TrimLeft(digits, "0")
    if coefficient == "" {
        negative = false
        coefficient = "0"
    }
    return parsedDecimalParts{negative, coefficient, scale}, true
}

func (p parsedDecimalParts) equalityKey() parsedDecimalEqualityKey {
    if p.coefficient == "0" {
        return parsedDecimalEqualityKey{significant:"0"}
    }
    significant := strings.TrimRight(p.coefficient,"0")
    power := -p.scale + int64(len(p.coefficient)-len(significant))
    return parsedDecimalEqualityKey{p.negative,significant,power}
}

func parsedFloatDecimalEqualityKey(n *PFloatLit) (parsedDecimalEqualityKey, bool) {
    if n != nil && n.parsedWitness != nil {
        if strings.HasPrefix(n.parsedToken,"0x") || strings.HasPrefix(n.parsedToken,"0X") {
            return parsedDecimalEqualityKey{},false
        }
        return n.sourceFloatWitnessKey()
    }
    if n == nil || n.Lit == nil || n.Lit.IsInf() {
        return parsedDecimalEqualityKey{}, false
    }
    token, ok := n.ParsedFloatLiteralToken()
    if !ok || len(token) > parsedDecimalEqualityMaxToken || !parsedDecimalEqualityToken.MatchString(token) ||
        len(n.decimalText) == 0 || len(n.decimalText) > parsedDecimalEqualityMaxToken+32 {
        return parsedDecimalEqualityKey{}, false
    }
    text := strings.ReplaceAll(token,"_","")
    if i := strings.IndexAny(text,"eE"); i >= 0 {
        exponent, err := strconv.ParseInt(text[i+1:],10,32)
        if err != nil || exponent < -parsedDecimalEqualityMaxExponent || exponent > parsedDecimalEqualityMaxExponent {
            return parsedDecimalEqualityKey{}, false
        }
    }
    original, ok := decimalEqualityParts(text)
    if !ok { return parsedDecimalEqualityKey{}, false }
    retained, ok := decimalEqualityParts(n.decimalText)
    if !ok || original != retained {
        return parsedDecimalEqualityKey{}, false
    }

    // Only check that the retained, mutable native numeric projection still
    // matches this node's admitted parser token, as closure_float_provenance.go
    // does. This is NOT equality between the two AST numbers: the key below
    // comes solely from the exact decimal coefficient and power.
    projected, _, err := big.ParseFloat(text,10,uint(max(128,4*len(text))),big.ToNearestEven)
    if err != nil || projected.IsInf() {
        return parsedDecimalEqualityKey{}, false
    }
    if projected.Sign() == 0 {
        projected.SetInt64(0)
    }
    if projected.Cmp(n.Lit) != 0 || projected.Prec() != n.Lit.Prec() ||
        projected.Mode() != n.Lit.Mode() || projected.Signbit() != n.Lit.Signbit() {
        return parsedDecimalEqualityKey{}, false
    }
    return original.equalityKey(), true
}

// EqualParsedDecimalFloatLiterals implements scala.math.BigDecimal.equals
// for two independently admitted parser-produced decimal PFloatLit values.
// supported=false is not an inequality result; the caller must resolve the
// unsupported case separately. The method intentionally does not interpret
// a leading unary-minus AST, hexadecimal floats, or arbitrary synthetic
// binary literals.
func EqualParsedDecimalFloatLiterals(left,right *PFloatLit) (equal,supported bool) {
    l, ok := parsedFloatDecimalEqualityKey(left)
    if !ok { return false,false }
    r, ok := parsedFloatDecimalEqualityKey(right)
    if !ok { return false,false }
    return l == r,true
}
