// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite for Kiama 2.3.0 util/Positions.scala and
// Memoiser.scala IdentityKeys (MapMaker.weakKeys).
// Independently expressed for retained, self-bound native frontend nodes.
// This is dormant: no general Positions replacement, vector occurrence
// representation, or existing owner activation is provided here.
package frontend

import (
    "reflect"
    "runtime"
    "sync"
    "weak"

    "gobra-direct/frontend/sourcebase"
)

type retainedPositionIdentityUnavailable struct{}
func (*retainedPositionIdentityUnavailable) Error() string {
    return "unresolved retained frontend position identity"
}

// The embedded marker is part of the actual node allocation. It is not
// a value/product key, an attribute-monitor token, or a numeric address.
func (p *pNodeMarker) retainedPositionMarker() *pNodeMarker { return p }

func retainedPositionIdentity(n PNode) *pNodeMarker {
    v:=reflect.ValueOf(n)
    if !v.IsValid() || v.Kind()!=reflect.Pointer || v.IsNil() {
        panic(&retainedPositionIdentityUnavailable{})
    }
    owner,ok:=n.(interface{retainedPositionMarker() *pNodeMarker})
    if !ok { panic(&retainedPositionIdentityUnavailable{}) }
    marker:=owner.retainedPositionMarker()
    if marker==nil || marker.self!=n {
        panic(&retainedPositionIdentityUnavailable{})
    }
    return marker
}

// This identity table is admitted only for the actual retained node marker
// the actual erased source Option cell, the actual body Tuple2, and the
// actual retained Vector cell in the admitted fifty-five views, not occurrence tokens.
type retainedPositionOwner interface { pNodeMarker | sourceAstOptionCell | SourceBodyPair | sourceAstVectorCell }
type retainedPositionTable[K retainedPositionOwner] struct {
    mu sync.Mutex
    values map[weak.Pointer[K]]*retainedPositionEntry
}

// The nonzero allocation is distinct per insertion. It carries no node,
// position, or table reference, so a cleanup can identify its entry
// without keeping either owner or value alive.
type retainedPositionGeneration struct { _ byte }

type retainedPositionEntry struct {
    value sourcebase.Position
    generation *retainedPositionGeneration
    cleanup runtime.Cleanup
}

type retainedPositionCleanup[K retainedPositionOwner] struct {
    table weak.Pointer[retainedPositionTable[K]]
    key weak.Pointer[K]
    generation *retainedPositionGeneration
}

func pruneRetainedPosition[K retainedPositionOwner](c retainedPositionCleanup[K]) {
    if table:=c.table.Value(); table!=nil {
        table.mu.Lock()
        if entry:=table.values[c.key]; entry!=nil && entry.generation==c.generation {
            delete(table.values,c.key)
        }
        table.mu.Unlock()
    }
}

func (t *retainedPositionTable[K]) get(owner *K) (sourcebase.Position,bool) {
    key:=weak.Make(owner)
    defer runtime.KeepAlive(owner)
    t.mu.Lock()
    defer t.mu.Unlock()
    entry:=t.values[key]
    if entry==nil { return sourcebase.Position{},false }
    return entry.value,true
}

// Source Memoiser.put/putIfAbsent. The cleanup is attached to the actual
// node allocation's embedded marker or the actual Option object, not a
// separately held monitor or identity token. Go weak.Pointer and AddCleanup
// support pointers to fields. No strong owner reference is in the cleanup arg.
func (t *retainedPositionTable[K]) put(owner *K,value sourcebase.Position,onlyAbsent bool) {
    defer runtime.KeepAlive(owner)
    key:=weak.Make(owner)
    t.mu.Lock()
    defer t.mu.Unlock()
    if entry:=t.values[key]; entry!=nil {
        if !onlyAbsent { entry.value=value }
        return
    }
    if t.values==nil {
        t.values=make(map[weak.Pointer[K]]*retainedPositionEntry)
    }
    entry:=&retainedPositionEntry{value:value,generation:new(retainedPositionGeneration)}
    entry.cleanup=runtime.AddCleanup(owner,pruneRetainedPosition[K],retainedPositionCleanup[K]{weak.Make(t),key,entry.generation})
    t.values[key]=entry
}

func (t *retainedPositionTable[K]) remove(owner *K) {
    key:=weak.Make(owner)
    defer runtime.KeepAlive(owner)
    t.mu.Lock()
    entry:=t.values[key]
    delete(t.values,key)
    t.mu.Unlock()
    if entry!=nil {
        // Stop is guaranteed only while the exact original pointer is live.
        entry.cleanup.Stop()
        runtime.KeepAlive(owner)
    }
}

func (t *retainedPositionTable[K]) reset() {
    // Detach the complete old map before retiring its handles. No old
    // callback may delete a new same-key insertion after this clear.
    t.mu.Lock()
    retired:=t.values
    t.values=nil
    t.mu.Unlock()
    for key,entry:=range retired {
        if marker:=key.Value(); marker!=nil {
            entry.cleanup.Stop()
            runtime.KeepAlive(marker)
        }
        // If the pointer is no longer reachable, Stop is not guaranteed.
        // A queued cleanup holds only the weak table/key and the retired
        // generation; its conditional deletion cannot touch a new entry.
    }
}

// Two independent maps, matching source Positions. This typed prerequisite
// admits only actual nonnil, self-bound retained PNode identities. General
// Scala Any and Seq identities (including resetAt(t: Seq[Any]) itself) are
// deliberately not represented by this interface.
type retainedNodePositions struct {
    start,finish retainedPositionTable[pNodeMarker]
}

func (p *retainedNodePositions) GetStart(n PNode) (sourcebase.Position,bool) {
    return p.start.get(retainedPositionIdentity(n))
}
func (p *retainedNodePositions) GetFinish(n PNode) (sourcebase.Position,bool) {
    return p.finish.get(retainedPositionIdentity(n))
}
func (p *retainedNodePositions) SetStart(n PNode,v sourcebase.Position) {
    p.start.put(retainedPositionIdentity(n),v,true)
}
func (p *retainedNodePositions) SetFinish(n PNode,v sourcebase.Position) {
    p.finish.put(retainedPositionIdentity(n),v,true)
}
func (p *retainedNodePositions) SetAllPositions(n PNode,v sourcebase.Position) {
    p.SetStart(n,v)
    p.SetFinish(n,v)
}

func dupRetainedNodeRangePos[N PNode](p *retainedNodePositions,a,b PNode,n N) N {
    if start,found:=p.start.get(retainedPositionIdentity(a)); found {
        p.start.put(retainedPositionIdentity(n),start,false)
    }
    if finish,found:=p.finish.get(retainedPositionIdentity(b)); found {
        p.finish.put(retainedPositionIdentity(n),finish,false)
    }
    return n
}
func dupRetainedNodePos[N PNode](p *retainedNodePositions,a PNode,n N) N {
    return dupRetainedNodeRangePos(p,a,a,n)
}
func (p *retainedNodePositions) Reset() {
    p.start.reset()
    p.finish.reset()
}
func (p *retainedNodePositions) ResetAllAt(nodes []PNode) {
    // Source invokes startMap.resetAllAt(ts) before finishMap.resetAllAt(ts).
    for _,n:=range nodes { p.start.remove(retainedPositionIdentity(n)) }
    for _,n:=range nodes { p.finish.remove(retainedPositionIdentity(n)) }
}
