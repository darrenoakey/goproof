// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala173, ParseTreeTranslator.scala712–742,2624–2628
// and Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// The initial visitListNode constructor maps and range-positions the specs.
// The subsequent expanded map result is fresh and unpositioned.
package frontend

type SourceConstSpecsVector struct {
    cell *sourceAstVectorCell
}

type sourceConstSpecsVectorRepresentationUnavailable struct{}
func (*sourceConstSpecsVectorRepresentationUnavailable) Error() string {
    return "unresolved constant specs source Vector representation"
}
func (v SourceConstSpecsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceConstSpecsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual visitListNode/expanded map and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceConstSpecsVectorResult(values []*PConstSpec) SourceConstSpecsVector {
    if len(values)==0 { return SourceConstSpecsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceConstSpecsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceConstSpecsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceConstSpecsVectorFromMapped(values []*PConstSpec) SourceConstSpecsVector {
    return newSourceConstSpecsVectorResult(values)
}
func NewSourceConstSpecsVectorFromBuilderResult(values []*PConstSpec) SourceConstSpecsVector {
    return newSourceConstSpecsVectorResult(values)
}
func (v SourceConstSpecsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceConstSpecsVector) At(i int) *PConstSpec {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PConstSpec)
    if !ok { panic(&sourceConstSpecsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceConstSpecsVector) Values() []*PConstSpec {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PConstSpec,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PConstSpec)
        if !ok { panic(&sourceConstSpecsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceConstSpecsVectorElements(v any) ([]*PConstSpec,bool) {
    vector,ok:=v.(SourceConstSpecsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
