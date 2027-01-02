// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GoifyingPrinter.scala:25-43. Kiama 2.3.0 Decorators.scala:47-64.
// Dormant, synchronous rendering; the printer and its per-render attribute
// do not escape. The ordinary constructor remains unchanged.
package separation

import (
	ast "gobra-direct/ast/frontend"
	sb "gobra-direct/frontend/sourcebase"
)

// FormatScopedGoified renders the original package using the concrete
// published owner's tree and the classifier bound to this same operation.
// It deliberately exposes no reusable scoped printer or alternate tree API.
func FormatScopedGoified(classifier GhostClassifier, tree *sb.Tree[ast.PNode], scope *sb.AttributeScope, pkg *ast.PPackage) string {
	if classifier == nil || tree == nil || scope == nil || pkg == nil {
		panic("scoped goifying requires its classifier, owner tree, request scope and original package")
	}
	p := &GoifyingPrinter{classifier:classifier}
	p.DefaultPrettyPrinterBase = newGhostPrinterBase(p)
	decorators := sb.NewDecorators[ast.PNode](tree)
	// The source lazy val belongs to this printer. It is only forced after
	// a unique parent has been obtained. No separate scope is created.
	var inGoifiedScope *sb.ScopedCachedAttribute[ast.PNode, bool]
	p.scopedWithinGoifiedScope = func(n ast.PNode) bool {
		parents := tree.Parent().Apply(n)
		if len(parents) != 1 { return false }
		if inGoifiedScope == nil {
			inGoifiedScope = sb.ScopedDownDefault(decorators,
				func(n ast.PNode) *sb.AttributeNode { return n.AttributeNode() },
				func(*sb.AttributeScope) bool { return false },
				func(_ *sb.AttributeScope, n ast.PNode) (bool, bool) {
					switch m := n.(type) {
					case *ast.PFPredicateDecl, *ast.PMPredicateDecl, *ast.PClosureSpecDecl, *ast.PFunctionSpec,
						ast.PGhostStatement, *ast.PUnfolding, *ast.PAsserting:
						return true, true
					case ast.PMember:
						return classifier.IsMemberGhost(m), true
					case ast.PStatement:
						return classifier.IsStmtGhost(m), true
					}
					return false, false
				})
		}
		return inGoifiedScope.ApplyIn(scope, parents[0])
	}
	return p.Format(pkg)
}
