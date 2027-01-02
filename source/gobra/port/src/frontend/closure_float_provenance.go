// Source provenance for pinned Gobra closure proof product equality.
// This deliberately does not change the parser or pretty printer.
package frontend

import (
	"math"
	"math/big"
	"regexp"
	"strings"

	ast "gobra-direct/ast/frontend"
)

// Exact DECIMAL_FLOAT_LIT alphabet after the GobraLexer token is isolated.
// Its decimal-point lookarounds only disambiguate surrounding source.
var closureProofDecimalFloatToken = regexp.MustCompile(
	`^(?:[0-9](?:_?[0-9])*(?:\.(?:[0-9](?:_?[0-9])*)?(?:[eE][+-]?[0-9](?:_?[0-9])*)?|[eE][+-]?[0-9](?:_?[0-9])*)|\.[0-9](?:_?[0-9])*(?:[eE][+-]?[0-9](?:_?[0-9])*)?)$`)

// ClosureProofDecimalProjection returns exact parser decimal provenance.
func ClosureProofDecimalProjection(n *ast.PFloatLit, token string) (string, bool) {
	if len(token)>4096 || !closureProofDecimalFloatToken.MatchString(token) {
		return "", false
	}
	return closureProofFloatProjection(n,token,strings.ReplaceAll(token,"_",""))
}

// ClosureProofHexProjection compares the present AST number to the bounded
// JDK 21 decimal display generated from independently rounded bits, not from old token
// parsing. It never allocates normalized storage proportional to token size.
func ClosureProofHexProjection(n *ast.PFloatLit, token string, roundedBits uint64) bool {
	x:=math.Float64frombits(roundedBits)
	if math.IsNaN(x) || math.IsInf(x,0) { return false }
	_, ok:=closureProofFloatProjection(n,token,scalaDoubleDecimal(x))
	return ok
}

func closureProofFloatProjection(n *ast.PFloatLit, token, text string) (string, bool) {
	if n==nil || n.Lit==nil || n.Lit.IsInf() {
		return "", false
	}
	actual, hasToken:=n.ParsedFloatLiteralToken()
	if !hasToken || actual!=token {
		return "", false
	}
	decimal, ok := canonicalFloatDecimal(text)
	if !ok {
		return "", false
	}
	projected, _, err := big.ParseFloat(text, 10, uint(max(128, 4*len(text))), big.ToNearestEven)
	if err != nil {
		return "", false
	}
	if projected.Sign() == 0 {
		projected.SetInt64(0)
	}
	if projected.Cmp(n.Lit) != 0 || projected.Prec() != n.Lit.Prec() ||
		projected.Mode() != n.Lit.Mode() || projected.Signbit() != n.Lit.Signbit() {
		return "", false
	}
	return decimal, true
}
