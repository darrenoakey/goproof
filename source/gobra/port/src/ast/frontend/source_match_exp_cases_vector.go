// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala1071–1073: the eager distinct concrete collect result is
// unpositioned and retained outside the case-class Product.
package frontend

type SourceMatchExpCasesVector struct {
    cell *sourceAstVectorCell
}

type sourceMatchExpCasesVectorRepresentationUnavailable struct{}
func (*sourceMatchExpCasesVectorRepresentationUnavailable) Error() string {
    return "unresolved match-expression cases source Vector representation"
}
func (v SourceMatchExpCasesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceMatchExpCasesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual asScala.toVector.map result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceMatchExpCasesVectorResult(values []*PMatchExpCase) SourceMatchExpCasesVector {
    if len(values)==0 { return SourceMatchExpCasesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceMatchExpCasesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceMatchExpCasesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceMatchExpCasesVectorFromMapped(values []*PMatchExpCase) SourceMatchExpCasesVector {
    return newSourceMatchExpCasesVectorResult(values)
}
func NewSourceMatchExpCasesVectorFromBuilderResult(values []*PMatchExpCase) SourceMatchExpCasesVector {
    return newSourceMatchExpCasesVectorResult(values)
}
func (v SourceMatchExpCasesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceMatchExpCasesVector) Values() []*PMatchExpCase {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PMatchExpCase,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PMatchExpCase)
        if !ok { panic(&sourceMatchExpCasesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceMatchExpCasesVectorElements(v any) ([]*PMatchExpCase,bool) {
    vector,ok:=v.(SourceMatchExpCasesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
func (SourceMatchExpCasesVector) SourceAstVectorPositionKey() {}
