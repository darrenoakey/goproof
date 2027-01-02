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

type SourceSelectRecvVector struct {
    cell *sourceAstVectorCell
}

type sourceSelectRecvVectorRepresentationUnavailable struct{}
func (*sourceSelectRecvVectorRepresentationUnavailable) Error() string {
    return "unresolved select receive clauses source Vector representation"
}
func (v SourceSelectRecvVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceSelectRecvVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual collect result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceSelectRecvVectorResult(values []*PSelectRecv) SourceSelectRecvVector {
    if len(values)==0 { return SourceSelectRecvVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceSelectRecvVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceSelectRecvVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceSelectRecvVectorFromMapped(values []*PSelectRecv) SourceSelectRecvVector {
    return newSourceSelectRecvVectorResult(values)
}
func NewSourceSelectRecvVectorFromBuilderResult(values []*PSelectRecv) SourceSelectRecvVector {
    return newSourceSelectRecvVectorResult(values)
}
func (v SourceSelectRecvVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceSelectRecvVector) At(i int) *PSelectRecv {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PSelectRecv)
    if !ok { panic(&sourceSelectRecvVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceSelectRecvVector) Values() []*PSelectRecv {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PSelectRecv,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PSelectRecv)
        if !ok { panic(&sourceSelectRecvVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceSelectRecvVectorElements(v any) ([]*PSelectRecv,bool) {
    vector,ok:=v.(SourceSelectRecvVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
