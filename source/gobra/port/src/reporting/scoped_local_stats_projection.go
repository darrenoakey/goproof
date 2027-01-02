// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StatsCollector.scala:147-200,265-283,379-395.
// Dormant request-bound later Stats member projection.
package reporting

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)

// A deferred projection retains an owner and request, not the scope of
// TypeCheckSuccessMessage. A later actual member event opens its own
// synchronous report operation. The current StatsTypeInfo storage and
// success-message wiring remain unchanged.
type DeferredStatsMemberProjection interface {
    ProjectStatsMemberInformation(ast.PNode,vpr.Member) GobraMemberInfo
}

// A stored task projection additionally owns its deferred-request join.
// Replacement or task-finished removes the holder, then retires it once.
type DeferredStatsTaskProjection interface {
    DeferredStatsMemberProjection
    RetireStatsTask()
}

// The event owner must use this entry for each actual addViperMember
// projection, not precompute speculative statistics at TypeCheckSuccess.
// Preserve the collector's existing query serialization; no result lock
// is held while calling the projection. All event producers, including
// the final task-finished event, must join before request Seal.
func (s *StatsCollector) GetDeferredStatsMemberInformation(p ast.PNode, projection DeferredStatsMemberProjection, member vpr.Member) GobraMemberInfo {
    if projection==nil { panic("deferred Stats projection requires its actual owner") }
    s.typeInfoMu.Lock()
    defer s.typeInfoMu.Unlock()
    return projection.ProjectStatsMemberInformation(p,member)
}

// The event view owns the real compact transitive source query. Only a
// local tree miss invokes it; technical unavailability propagates before
// any foreign tree search. A known complete search with no matching tree
// retains the source violation. Recursive attribution always restarts
// from the original TypeInfo, not the selected foreign owner.
func ProjectScopedStatsMemberInformation(p ast.PNode, typeInfo StatsTypeInfo, member vpr.Member) GobraMemberInfo {
    if typeInfo==nil { panic("scoped Stats projection requires its actual owner queries") }
    owning:=typeInfo
    if !treeContains(owning.Tree(),p) {
        owning=nil
        for _,imported:=range typeInfo.StatsTransitiveTypeInfos() {
            if treeContains(imported.Tree(),p) {
                owning=imported
                break
            }
        }
        util.ViolationCondition(owning!=nil,func()string{return "Couldn't find typeInfo for node "+p.FormattedShort()})
    }
    root:=owning.Tree().OriginalRoot().(*ast.PPackage)
    pkgName:=root.PackageClause.ID.Name
    pkg:=root.Info
    pkgID:=pkg.ID()
    builtIn:=pkg.IsBuiltIn
    imported:=typeInfo.Tree().OriginalRoot()!=owning.Tree().OriginalRoot()
    if result,ok:=statsMemberInfoFromNode(p,pkgID,pkgName,imported,builtIn);ok { return result }
    if _,ok:=p.(*ast.PClosureDecl);ok {
        parent,found:=owning.EnclosingFunctionOrMethod(p)
        if !found { panic(rt.NewNoSuchElementException("None.get")) }
        return ProjectScopedStatsMemberInformation(parent,typeInfo,member)
    }
    return ProjectScopedStatsMemberInformation(owning.CodeRoot(p),typeInfo,member)
}
