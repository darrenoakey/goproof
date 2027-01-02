// Retain the parser's original source ABI; the exact token/rounding law
// lives at the AST layer so source equality can share it without a cycle.
package frontend

import ast "gobra-direct/ast/frontend"

func RoundParsedHexFloat64Bits(token string) (bits uint64, admitted, finite bool) {
	return ast.RoundParsedHexFloat64Bits(token)
}
