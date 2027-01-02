// Dormant bridge for Info.getErasedGhostCode's lazy success-report payload.
// Do not construct a full success message before Goifying and deferred Stats
// have their real request-bound owners. No public TypeInfo facade is implied.
package context

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info"
	"gobra-direct/util"
)

type scopedGhostLessReportOwner interface {
	ScopedErasedGhostCode(*info.ScopedRequestEvidence, *ast.PPackage) string
}

func scopedJoinedErasedGhostCode(t info.TypeInfoImpl, request *info.ScopedRequestEvidence, pkg *ast.PPackage) string {
	owner, ok := t.(scopedGhostLessReportOwner)
	if !ok || request == nil || pkg == nil { util.Violation("scoped ghost erasing requires its published owner, request and original package") }
	if !request.ObserveSourceReportDemand(){util.Violation("scoped lazy report requires its actual open producer")}
	return owner.ScopedErasedGhostCode(request, pkg)
}
