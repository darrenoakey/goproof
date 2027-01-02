// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala1071–1073: the eager distinct concrete collect result is
// unpositioned and retained outside the case-class Product.
package frontend

type SourceMatchExpDefaultsVector struct {
    cell *sourceAstVectorCell
}

type sourceMatchExpDefaultsVectorRepresentationUnavailable struct{}
func (*sourceMatchExpDefaultsVectorRepresentationUnavailable) Error() string {
    return "unresolved match-expression defaults source Vector representation"
}
func (v SourceMatchExpDefaultsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceMatchExpDefaultsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual asScala.toVector.map result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceMatchExpDefaultsVectorResult(values []*PMatchExpDefault) SourceMatchExpDefaultsVector {
    if len(values)==0 { return SourceMatchExpDefaultsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceMatchExpDefaultsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceMatchExpDefaultsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceMatchExpDefaultsVectorFromMapped(values []*PMatchExpDefault) SourceMatchExpDefaultsVector {
    return newSourceMatchExpDefaultsVectorResult(values)
}
func NewSourceMatchExpDefaultsVectorFromBuilderResult(values []*PMatchExpDefault) SourceMatchExpDefaultsVector {
    return newSourceMatchExpDefaultsVectorResult(values)
}
func (v SourceMatchExpDefaultsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceMatchExpDefaultsVector) Values() []*PMatchExpDefault {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PMatchExpDefault,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PMatchExpDefault)
        if !ok { panic(&sourceMatchExpDefaultsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceMatchExpDefaultsVectorElements(v any) ([]*PMatchExpDefault,bool) {
    vector,ok:=v.(SourceMatchExpDefaultsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
func (SourceMatchExpDefaultsVector) SourceAstVectorPositionKey() {}
