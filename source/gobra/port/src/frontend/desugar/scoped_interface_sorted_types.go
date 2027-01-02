// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Desugar.scala:3555-3561, Program.scala:1363-1371, Names.scala:55-90.
// Dormant typed constructor boundary only; no interface table is activated.
package desugar

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/frontend/sourcebase/scalasorted"
)

// Input is the ACTUAL successful source implTs.map(typeD(...)).toSeq,
// in its retained source Set iterator order. The exact named source
// Type.compare and concrete source AnyRef.eq are fixed here; neither
// structural equality nor pretty-string comparison substitutes.
// The RB factory itself observes identity and then comparison only at the
// same demanded nodes as source; compare-zero retains the first object.
func scopedInterfaceImplementationSortedTypes(sequence []in.Type) (scalasorted.Set[in.Type], bool) {
	// A fresh Ops represents each actual implicit Ordering.ordered object.
	ops, known := scalasorted.NewOps(in.ScopedSourceInternalTypeSame, in.SourceInternalTypeCompare)
	if !known {
		return scalasorted.Set[in.Type]{}, false
	}
	return scalasorted.FromSeq(sequence, ops)
}
