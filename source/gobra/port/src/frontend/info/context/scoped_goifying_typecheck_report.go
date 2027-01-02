// Dormant bridge for Info.getGoifiedGhostCode's lazy success-report payload.
// A complete message still requires the real deferred Stats owner; no
// public TypeInfo facade or message publication is introduced here.
package context

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info"
	"gobra-direct/util"
)

type scopedGoifyingReportOwner interface {
	ScopedGoifiedGhostCode(*info.ScopedRequestEvidence, *ast.PPackage) string
}

func scopedJoinedGoifiedGhostCode(t info.TypeInfoImpl, request *info.ScopedRequestEvidence, pkg *ast.PPackage) string {
	owner, ok := t.(scopedGoifyingReportOwner)
	if !ok || request == nil || pkg == nil { util.Violation("scoped goifying requires its published owner, request and original package") }
	if !request.ObserveSourceReportDemand(){util.Violation("scoped lazy report requires its actual open producer")}
	return owner.ScopedGoifiedGhostCode(request, pkg)
}
