// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Info.scala:398,425-427. Dormant lazy success-report callback only.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info"
	gs "gobra-direct/frontend/info/implementation/typing/ghost/separation"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

func (t *TypeInfoImpl) ScopedGoifiedGhostCode(request *info.ScopedRequestEvidence, pkg *ast.PPackage) string {
	if request == nil || pkg == nil { util.Violation("scoped goifying requires its request and original package") }
	owner := t.requireScopedOwner().requireGhostOwner()
	op, open := request.Begin(info.ScopedRequestReport)
	if !open { util.Violation("scoped goifying request is already sealed") }
	return info.RunScopedRequestOperation(op, sourcebase.NewAttributeScope(), func(s *sourcebase.AttributeScope) string {
		classifier := scopedGhostPrinterClassifier{owner:owner, scope:s}
		text := gs.FormatScopedGoified(classifier, t.Tree(), s, pkg)
		if err := scopedTechnicalFailureAfterJoin(s.ScopedTechnicalEvidence()); err != nil { panic(err) }
		return text
	})
}
