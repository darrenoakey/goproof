// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Kiama 2.3.0 util/Positions.scala and Memoiser.scala
// IdentityKeys. This domain consists only of actual immutable Option objects
// (Scala Some/None); the typed view does not create a separately keyed object.
// The actual shared Positions owner routes the admitted Option key domain
// here. The other legacy position domains remain independent prerequisites.
package frontend

import "gobra-direct/frontend/sourcebase"

// Every typed SourceAstOption view exposes its retained actual cell to this
// package. The uninitialised view is rejected by sourceCell before key use.
type retainedSourceOptionIdentity interface {
    sourceCell() *sourceAstOptionCell
}

type retainedSourceOptionPositions struct {
    start,finish retainedPositionTable[sourceAstOptionCell]
}

// NewFrontendPositions constructs the actual parser Positions owner with a
// weak Option-key, body-pair, and admitted Vector domains on the same owner.
// Other keys still follow the legacy owner.
func NewFrontendPositions() *sourcebase.Positions {
    return sourcebase.NewPositionsWithSourceOptionBodyPairAndVectorDomains(&retainedSourceOptionDomain{}, &retainedSourceBodyPairDomain{}, &retainedSourceAstVectorDomain{})
}
type retainedSourceOptionDomain struct { positions retainedSourceOptionPositions }
func (d *retainedSourceOptionDomain) key(key sourcebase.SourceOptionPositionKey) *sourceAstOptionCell {
    // Only the admitted real source Option families and their actual
    // statement covariance view. All None views share the one cell.
    o,ok:=retainedAstNodeOption(key)
    if !ok { panic(&retainedPositionIdentityUnavailable{}) }
    return o.sourceCell()
}
func (d *retainedSourceOptionDomain) table(finish bool) *retainedPositionTable[sourceAstOptionCell] {
    if finish { return &d.positions.finish }
    return &d.positions.start
}
func (d *retainedSourceOptionDomain) Get(key sourcebase.SourceOptionPositionKey,finish bool) (sourcebase.Position,bool) {
    return d.table(finish).get(d.key(key))
}
func (d *retainedSourceOptionDomain) Put(key sourcebase.SourceOptionPositionKey,value sourcebase.Position,finish,onlyAbsent bool) {
    d.table(finish).put(d.key(key),value,onlyAbsent)
}
func (d *retainedSourceOptionDomain) Remove(key sourcebase.SourceOptionPositionKey,finish bool) {
    d.table(finish).remove(d.key(key))
}
func (d *retainedSourceOptionDomain) Reset(finish bool) { d.table(finish).reset() }

func (p *retainedSourceOptionPositions) GetStart(o retainedSourceOptionIdentity) (sourcebase.Position,bool) {
    return p.start.get(o.sourceCell())
}
func (p *retainedSourceOptionPositions) GetFinish(o retainedSourceOptionIdentity) (sourcebase.Position,bool) {
    return p.finish.get(o.sourceCell())
}
func (p *retainedSourceOptionPositions) SetStart(o retainedSourceOptionIdentity,v sourcebase.Position) {
    p.start.put(o.sourceCell(),v,true)
}
func (p *retainedSourceOptionPositions) SetFinish(o retainedSourceOptionIdentity,v sourcebase.Position) {
    p.finish.put(o.sourceCell(),v,true)
}
func (p *retainedSourceOptionPositions) SetAllPositions(o retainedSourceOptionIdentity,v sourcebase.Position) {
    p.SetStart(o,v)
    p.SetFinish(o,v)
}

// Source Positions.dupRangePos: absent source entries leave the corresponding
// target entries alone; a present entry overwrites. Start precedes finish.
func dupRetainedSourceOptionRangePos[O retainedSourceOptionIdentity](p *retainedSourceOptionPositions,a,b retainedSourceOptionIdentity,o O) O {
    if start,found:=p.start.get(a.sourceCell()); found {
        p.start.put(o.sourceCell(),start,false)
    }
    if finish,found:=p.finish.get(b.sourceCell()); found {
        p.finish.put(o.sourceCell(),finish,false)
    }
    return o
}
func dupRetainedSourceOptionPos[O retainedSourceOptionIdentity](p *retainedSourceOptionPositions,a retainedSourceOptionIdentity,o O) O {
    return dupRetainedSourceOptionRangePos(p,a,a,o)
}

// The actual PositionedAstNode.pos() Some(value) and body-range source
// producers use node sources and an Option target. Both domains retain their
// actual object identity; the separate typed maps here are disjoint key
// domains of source Positions, not new source owners or a live replacement.
func dupRetainedNodeToSourceOptionRangePos[O retainedSourceOptionIdentity](nodes *retainedNodePositions,options *retainedSourceOptionPositions,a,b PNode,o O) O {
    if start,found:=nodes.GetStart(a); found {
        options.start.put(o.sourceCell(),start,false)
    }
    if finish,found:=nodes.GetFinish(b); found {
        options.finish.put(o.sourceCell(),finish,false)
    }
    return o
}
func dupRetainedNodeToSourceOptionPos[O retainedSourceOptionIdentity](nodes *retainedNodePositions,options *retainedSourceOptionPositions,a PNode,o O) O {
    return dupRetainedNodeToSourceOptionRangePos(nodes,options,a,a,o)
}

func (p *retainedSourceOptionPositions) Reset() {
    p.start.reset()
    p.finish.reset()
}
func (p *retainedSourceOptionPositions) ResetAllAt(options []retainedSourceOptionIdentity) {
    for _,o:=range options { p.start.remove(o.sourceCell()) }
    for _,o:=range options { p.finish.remove(o.sourceCell()) }
}
