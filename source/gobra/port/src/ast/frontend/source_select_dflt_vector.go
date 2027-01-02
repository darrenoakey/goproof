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

type SourceSelectDfltVector struct {
    cell *sourceAstVectorCell
}

type sourceSelectDfltVectorRepresentationUnavailable struct{}
func (*sourceSelectDfltVectorRepresentationUnavailable) Error() string {
    return "unresolved select default clauses source Vector representation"
}
func (v SourceSelectDfltVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceSelectDfltVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual collect result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceSelectDfltVectorResult(values []*PSelectDflt) SourceSelectDfltVector {
    if len(values)==0 { return SourceSelectDfltVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceSelectDfltVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceSelectDfltVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceSelectDfltVectorFromMapped(values []*PSelectDflt) SourceSelectDfltVector {
    return newSourceSelectDfltVectorResult(values)
}
func NewSourceSelectDfltVectorFromBuilderResult(values []*PSelectDflt) SourceSelectDfltVector {
    return newSourceSelectDfltVectorResult(values)
}
func (v SourceSelectDfltVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceSelectDfltVector) At(i int) *PSelectDflt {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PSelectDflt)
    if !ok { panic(&sourceSelectDfltVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceSelectDfltVector) Values() []*PSelectDflt {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PSelectDflt,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PSelectDflt)
        if !ok { panic(&sourceSelectDfltVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceSelectDfltVectorElements(v any) ([]*PSelectDflt,bool) {
    vector,ok:=v.(SourceSelectDfltVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
