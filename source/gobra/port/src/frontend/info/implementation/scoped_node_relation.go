// Dormant scoped source relation access at the original Kiama lazy boundary.
// Kiama 2.3.0 relation/Tree.scala: child, parent, lastChild are lazy vals.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
)

// scopedNodeRelation is a method value of the one actual source tree.
// It carries no relation cache, node registry, substitute traversal or
// monitor. The real Tree accessor retains its original relation identity
// and initialization/retry behavior; construction never calls it.
type scopedNodeRelation func() *sourcebase.TreeRelation[ast.PNode]

func (r scopedNodeRelation) Apply(n ast.PNode) []ast.PNode {
    return r().Apply(n)
}
