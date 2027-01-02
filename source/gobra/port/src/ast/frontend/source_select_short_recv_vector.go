// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala304–316, ParseTreeTranslator.scala2169–2214
// and Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// The original map visits each communication clause once before five
// separate collect phases, in Send/Recv/AssRecv/ShortRecv/Dflt order.
// The retained final Vectors are unpositioned.
package frontend

type SourceSelectShortRecvVector struct {
    cell *sourceAstVectorCell
}

type sourceSelectShortRecvVectorRepresentationUnavailable struct{}
func (*sourceSelectShortRecvVectorRepresentationUnavailable) Error() string {
    return "unresolved select short receive clauses source Vector representation"
}
func (v SourceSelectShortRecvVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceSelectShortRecvVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual collect result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceSelectShortRecvVectorResult(values []*PSelectShortRecv) SourceSelectShortRecvVector {
    if len(values)==0 { return SourceSelectShortRecvVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceSelectShortRecvVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceSelectShortRecvVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceSelectShortRecvVectorFromMapped(values []*PSelectShortRecv) SourceSelectShortRecvVector {
    return newSourceSelectShortRecvVectorResult(values)
}
func NewSourceSelectShortRecvVectorFromBuilderResult(values []*PSelectShortRecv) SourceSelectShortRecvVector {
    return newSourceSelectShortRecvVectorResult(values)
}
func (v SourceSelectShortRecvVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceSelectShortRecvVector) At(i int) *PSelectShortRecv {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PSelectShortRecv)
    if !ok { panic(&sourceSelectShortRecvVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceSelectShortRecvVector) Values() []*PSelectShortRecv {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PSelectShortRecv,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PSelectShortRecv)
        if !ok { panic(&sourceSelectShortRecvVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceSelectShortRecvVectorElements(v any) ([]*PSelectShortRecv,bool) {
    vector,ok:=v.(SourceSelectShortRecvVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
