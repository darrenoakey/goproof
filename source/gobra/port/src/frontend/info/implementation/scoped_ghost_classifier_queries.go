// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostClassifier.scala:15-19; GhostTyping.scala:248-262, 292.
// Dormant owner-local queries; the caller retains the original scope.
// These do not publish or bind the still-incomplete owner graph.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    gs "gobra-direct/frontend/info/implementation/typing/ghost/separation"
    "gobra-direct/frontend/sourcebase"
)

func (g *scopedGhostOwner) StmtGhostIn(s *sourcebase.AttributeScope, n ast.PStatement) bool {
    return g.critical.stmtGhost.ApplyIn(s, n)
}

func (g *scopedGhostOwner) ExprGhostTypingIn(s *sourcebase.AttributeScope, n ast.PExpression) gs.GhostType {
    return g.locations.ExprTypingIn(s, n)
}

// GhostClassifier.isExprGhost invokes the typing query, not the separate
// cached ghostExprClassification used inside GhostTyping's recursive rules.
func (g *scopedGhostOwner) ExprGhostIn(s *sourcebase.AttributeScope, n ast.PExpression) bool {
    return g.ExprGhostTypingIn(s, n).IsGhost()
}

func (g *scopedGhostOwner) TypeGhostIn(s *sourcebase.AttributeScope, n ast.PType) bool {
    return g.isTypeGhost(s, n)
}

func (g *scopedGhostOwner) IdGhostIn(s *sourcebase.AttributeScope, n ast.PIdnNode) bool {
    return g.locations.IdIn(s, n)
}

func (g *scopedGhostOwner) GhostLocationIn(s *sourcebase.AttributeScope, n ast.PExpression) bool {
    return g.locations.LocationIn(s, n)
}

func (g *scopedGhostOwner) ExprPureIn(s *sourcebase.AttributeScope, n ast.PExpression) bool {
    return len(g.locations.o.IsPureExprIn(s, n)) == 0
}
