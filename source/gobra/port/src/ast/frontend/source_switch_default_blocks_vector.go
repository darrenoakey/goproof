// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala275–289, ParseTreeTranslator.scala1985–2027
// and Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// The original partitionMap visits each clause once, preserving order within
// each fresh nonempty result. Default blocks and case nodes are positioned;
// the Vectors themselves are unpositioned.
package frontend

type SourceSwitchDefaultBlocksVector struct {
    cell *sourceAstVectorCell
}

type sourceSwitchDefaultBlocksVectorRepresentationUnavailable struct{}
func (*sourceSwitchDefaultBlocksVectorRepresentationUnavailable) Error() string {
    return "unresolved switch default blocks source Vector representation"
}
func (v SourceSwitchDefaultBlocksVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceSwitchDefaultBlocksVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual partitionMap result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceSwitchDefaultBlocksVectorResult(values []*PBlock) SourceSwitchDefaultBlocksVector {
    if len(values)==0 { return SourceSwitchDefaultBlocksVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceSwitchDefaultBlocksVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceSwitchDefaultBlocksVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceSwitchDefaultBlocksVectorFromMapped(values []*PBlock) SourceSwitchDefaultBlocksVector {
    return newSourceSwitchDefaultBlocksVectorResult(values)
}
func NewSourceSwitchDefaultBlocksVectorFromBuilderResult(values []*PBlock) SourceSwitchDefaultBlocksVector {
    return newSourceSwitchDefaultBlocksVectorResult(values)
}
func (v SourceSwitchDefaultBlocksVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceSwitchDefaultBlocksVector) At(i int) *PBlock {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PBlock)
    if !ok { panic(&sourceSwitchDefaultBlocksVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceSwitchDefaultBlocksVector) Values() []*PBlock {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PBlock,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PBlock)
        if !ok { panic(&sourceSwitchDefaultBlocksVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceSwitchDefaultBlocksVectorElements(v any) ([]*PBlock,bool) {
    vector,ok:=v.(SourceSwitchDefaultBlocksVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
