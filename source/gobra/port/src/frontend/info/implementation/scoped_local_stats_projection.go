// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StatsCollector.scala:147-200,265-283,379-395; Enclosing.scala:75-76,91-92.
// Dormant deferred Stats owner; foreign order is available only in the
// independently admitted compact source dependency domain.
package implementation

import (
    "sync"

    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/reporting"
    "gobra-direct/util"
    vpr "gobra-direct/viper/silver"
)

// Scope-local projection failure, not a Gobra diagnostic or an invented
// Stats record. A source owner order or retained query that is not admitted
// must not produce a member projection.
type scopedStatsForeignOwnerUnavailable struct{}
func (*scopedStatsForeignOwnerUnavailable) Error() string {
    return "scoped Stats projection requires exact transitive TypeInfo owner ordering and retained source queries"
}

type scopedLocalStatsProjection struct {
    owner *TypeInfoImpl
    generation *info.ScopedTypeInfoGenerationID
    request *info.ScopedRequestEvidence
    mu sync.Mutex
    join *info.ScopedRequestJoin
    closed bool
    active int
}

var _ reporting.DeferredStatsTaskProjection = (*scopedLocalStatsProjection)(nil)

// The eventual actual success event may store this handle, which carries
// no live scope. Constructor generation is an identity witness only; it
// does not assert completion beyond the admitted compact foreign domain.
func (t *TypeInfoImpl) NewScopedLocalStatsProjection(request *info.ScopedRequestEvidence, generation *info.ScopedTypeInfoGenerationID) reporting.DeferredStatsTaskProjection {
    if request==nil||!t.ScopedTypeInfoReadyFor(generation,nil) {
        util.Violation("scoped Stats projection requires its request and same-generation published owner")
    }
    join,open:=request.BeginJoin()
    if !open { util.Violation("scoped Stats success request is already sealed") }
    return &scopedLocalStatsProjection{owner:t,generation:generation,request:request,join:join}
}

// Only an actually entered projection counts as active here. The outer
// verifier must still join its actual generated/entity event producers
// before sending task-finished and sealing the request. A late event
// cannot reopen the replaced or retired holder.
func (p *scopedLocalStatsProjection) enterStatsProjection() bool {
    p.mu.Lock()
    defer p.mu.Unlock()
    if p.closed { return false }
    p.active++
    return true
}

func (p *scopedLocalStatsProjection) leaveStatsProjection() {
    p.mu.Lock()
    p.active--
    var join *info.ScopedRequestJoin
    if p.closed&&p.active==0 { join=p.join; p.join=nil }
    p.mu.Unlock()
    if join!=nil { join.Release() }
}

func (p *scopedLocalStatsProjection) RetireStatsTask() {
    p.mu.Lock()
    p.closed=true
    var join *info.ScopedRequestJoin
    if p.active==0 { join=p.join; p.join=nil }
    p.mu.Unlock()
    if join!=nil { join.Release() }
}

// Called for a real later Stats member projection, never on success
// message construction. Open one operation with one scope for the
// original recursive queries. No scope escapes the callback. No late
// event can reopen an already-sealed request.
func (p *scopedLocalStatsProjection) ProjectStatsMemberInformation(n ast.PNode, member vpr.Member) reporting.GobraMemberInfo {
    if p==nil||p.request==nil||!p.owner.ScopedTypeInfoReadyFor(p.generation,nil) {
        util.Violation("scoped Stats event requires its request and same-generation published owner")
    }
    if !p.enterStatsProjection() { util.Violation("scoped Stats event arrived after task retirement") }
    defer p.leaveStatsProjection()
    // Actual admitted per-member projection, not mere holder creation.
    if !p.request.ObserveSourceReportDemand(){util.Violation("scoped Stats projection requires its actual open holder")}
    op,open:=p.request.Begin(info.ScopedRequestReport)
    if !open { util.Violation("scoped Stats event request is already sealed") }
    return info.RunScopedRequestOperation(op,sourcebase.NewAttributeScope(),func(s *sourcebase.AttributeScope) reporting.GobraMemberInfo {
        // This event owns one ephemeral Stats-only view and its scope.
        // Foreign views created by the transitive callback keep that same
        // scope; no holder retains them beyond this synchronous projection.
        original:=scopedStatsEventOwner{owner:p.owner,generation:p.generation,scope:s}
        result:=reporting.ProjectScopedStatsMemberInformation(n,original,member)
        if err:=scopedTechnicalFailureAfterJoin(s.ScopedTechnicalEvidence());err!=nil { panic(err) }
        return result
    })
}

// scopedStatsEventOwner is the existing narrow StatsTypeInfo interface on
// a synchronous stack. It is never a published public TypeInfo, never
// installed on the stored holder and never uses a legacy owner query.
type scopedStatsEventOwner struct {
    owner *TypeInfoImpl
    generation *info.ScopedTypeInfoGenerationID
    scope *sourcebase.AttributeScope
}

var _ reporting.StatsTypeInfo = scopedStatsEventOwner{}

func (v scopedStatsEventOwner) Tree() *sourcebase.Tree[ast.PNode] {
    if v.owner==nil||v.scope==nil||!v.owner.ScopedTypeInfoReadyFor(v.generation,nil) {
        panic(&scopedStatsForeignOwnerUnavailable{})
    }
    return v.owner.Tree()
}

func (v scopedStatsEventOwner) StatsTransitiveTypeInfos() []reporting.StatsTypeInfo {
    if v.scope==nil { panic(&scopedStatsForeignOwnerUnavailable{}) }
    owners,known:=scopedStatsTransitiveTypeInfos(v.owner,v.generation)
    if !known { panic(&scopedStatsForeignOwnerUnavailable{}) }
    result:=make([]reporting.StatsTypeInfo,0,len(owners))
    for _,owner:=range owners {
        result=append(result,scopedStatsEventOwner{owner:owner,generation:v.generation,scope:v.scope})
    }
    return result
}

func (v scopedStatsEventOwner) enclosingQueries() *scopedMayInit {
    if v.owner==nil||v.scope==nil||!v.owner.ScopedTypeInfoReadyFor(v.generation,nil) {
        panic(&scopedStatsForeignOwnerUnavailable{})
    }
    queries:=v.owner.requireScopedOwner().mayInit
    if queries==nil||queries.functionOrMethod==nil||queries.codeRoot==nil {
        panic(&scopedStatsForeignOwnerUnavailable{})
    }
    return queries
}

func (v scopedStatsEventOwner) EnclosingFunctionOrMethod(n ast.PNode) (ast.PFunctionOrMethodDecl,bool) {
    f:=v.enclosingQueries().functionOrMethod.ApplyIn(v.scope,n)
    return f.Value,f.Defined
}

func (v scopedStatsEventOwner) CodeRoot(n ast.PNode) ast.PCodeRootWithScope {
    return v.enclosingQueries().codeRoot.ApplyIn(v.scope,n)
}
