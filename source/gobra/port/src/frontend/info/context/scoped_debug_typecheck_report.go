// Private bridge to the real request-bound debug printer owner. Only the
// existing lazy TypeCheckDebugMessage callback is a caller of this bridge.
package context

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info"
	"gobra-direct/util"
)

type scopedDebugReportOwner interface {
	ScopedDebugTypeInfo(*info.ScopedRequestEvidence, *ast.PPackage) string
}

func scopedJoinedDebugTypeInfo(t info.TypeInfoImpl, request *info.ScopedRequestEvidence, pkg *ast.PPackage) string {
	owner, ok := t.(scopedDebugReportOwner)
	if !ok || request == nil || pkg == nil { util.Violation("scoped debug report requires its published owner, request and original package") }
	if !request.ObserveSourceReportDemand(){util.Violation("scoped lazy report requires its actual open producer")}
	return owner.ScopedDebugTypeInfo(request, pkg)
}
