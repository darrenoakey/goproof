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

type SourceSelectSendVector struct {
    cell *sourceAstVectorCell
}

type sourceSelectSendVectorRepresentationUnavailable struct{}
func (*sourceSelectSendVectorRepresentationUnavailable) Error() string {
    return "unresolved select send clauses source Vector representation"
}
func (v SourceSelectSendVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceSelectSendVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual collect result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceSelectSendVectorResult(values []*PSelectSend) SourceSelectSendVector {
    if len(values)==0 { return SourceSelectSendVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceSelectSendVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceSelectSendVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceSelectSendVectorFromMapped(values []*PSelectSend) SourceSelectSendVector {
    return newSourceSelectSendVectorResult(values)
}
func NewSourceSelectSendVectorFromBuilderResult(values []*PSelectSend) SourceSelectSendVector {
    return newSourceSelectSendVectorResult(values)
}
func (v SourceSelectSendVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceSelectSendVector) At(i int) *PSelectSend {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PSelectSend)
    if !ok { panic(&sourceSelectSendVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceSelectSendVector) Values() []*PSelectSend {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PSelectSend,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PSelectSend)
        if !ok { panic(&sourceSelectSendVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceSelectSendVectorElements(v any) ([]*PSelectSend,bool) {
    vector,ok:=v.(SourceSelectSendVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
