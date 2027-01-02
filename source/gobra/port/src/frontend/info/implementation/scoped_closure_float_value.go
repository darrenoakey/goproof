// Exact per-literal comparison value, not a rendering API.
package implementation

import (
	"strconv"
	"strings"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend"
)

func scopedClosureProofFloatValue(n *ast.PFloatLit) (string, bool) {
	if n == nil {
		return "", false
	}
	token, original := n.ParsedFloatLiteralToken()
	if !original || len(token) > 4096 {
		return "", false
	}
	hex := strings.HasPrefix(token, "0x") || strings.HasPrefix(token, "0X")
	if !hex {
		return frontend.ClosureProofFloatProjection(n, token, false)
	}
	coefficient, power, certified := jdk21HexLiteralDecimal(token)
	if !certified {
		return "", false
	}
	if _, unchanged := frontend.ClosureProofFloatProjection(n, token, true); !unchanged {
		return "", false
	}
	return strconv.FormatInt(coefficient, 10) + "e" + strconv.Itoa(power), true
}
