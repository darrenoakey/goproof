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

type SourceSelectAssRecvVector struct {
    cell *sourceAstVectorCell
}

type sourceSelectAssRecvVectorRepresentationUnavailable struct{}
func (*sourceSelectAssRecvVectorRepresentationUnavailable) Error() string {
    return "unresolved select assignment receive clauses source Vector representation"
}
func (v SourceSelectAssRecvVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceSelectAssRecvVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual collect result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceSelectAssRecvVectorResult(values []*PSelectAssRecv) SourceSelectAssRecvVector {
    if len(values)==0 { return SourceSelectAssRecvVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceSelectAssRecvVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceSelectAssRecvVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceSelectAssRecvVectorFromMapped(values []*PSelectAssRecv) SourceSelectAssRecvVector {
    return newSourceSelectAssRecvVectorResult(values)
}
func NewSourceSelectAssRecvVectorFromBuilderResult(values []*PSelectAssRecv) SourceSelectAssRecvVector {
    return newSourceSelectAssRecvVectorResult(values)
}
func (v SourceSelectAssRecvVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceSelectAssRecvVector) At(i int) *PSelectAssRecv {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PSelectAssRecv)
    if !ok { panic(&sourceSelectAssRecvVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceSelectAssRecvVector) Values() []*PSelectAssRecv {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PSelectAssRecv,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PSelectAssRecv)
        if !ok { panic(&sourceSelectAssRecvVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceSelectAssRecvVectorElements(v any) ([]*PSelectAssRecv,bool) {
    vector,ok:=v.(SourceSelectAssRecvVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
