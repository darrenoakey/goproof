// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// StmtTyping.scala synthetic expectedCallArgs and expectedResults comparisons.
package implementation

import ast "gobra-direct/ast/frontend"

// scopedProofMatchesNamedOperands compares exactly to the synthetic Scala
// Vector(PNamedOperand(PIdnUse(...))) without allocating or formatting nodes.
// The comparable input vectors are []PExpression and []PAssignee.
func scopedProofMatchesNamedOperands[N ast.PNode](actual []N, expected []string) bool {
	if len(actual) != len(expected) {
		return false
	}
	for i, expr := range actual {
		named, ok := any(expr).(*ast.PNamedOperand)
		if !ok || named == nil || named.Id == nil || named.Id.Name != expected[i] {
			return false
		}
	}
	return true
}
