// Dormant actual Stats projection factory at consumption of Info.scala's
// success TypeInfo thunk. No attribution scope is retained in the message.
package context

import (
    "gobra-direct/frontend/info"
    "gobra-direct/reporting"
    "gobra-direct/util"
)

type scopedStatsReportOwner interface {
    NewScopedLocalStatsProjection(*info.ScopedRequestEvidence,*info.ScopedTypeInfoGenerationID) reporting.DeferredStatsTaskProjection
}

func scopedJoinedStatsProjection(t info.TypeInfoImpl, request *ScopedCheckSourcesRequest) reporting.DeferredStatsTaskProjection {
    owner,ok:=t.(scopedStatsReportOwner)
    if !ok||request==nil { util.Violation("scoped Stats success requires its actual published owner and request") }
    return owner.NewScopedLocalStatsProjection(request.Evidence(),request.Generation())
}
