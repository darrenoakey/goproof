// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala946, ParseTreeTranslator.scala1010–1022:
// retain the actual unpositioned mapped string Vector.
package frontend

import "gobra-direct/util"

type SourceBackendAnnotationValuesVector struct { cell *sourceAstVectorCell }
type sourceBackendAnnotationValuesUnavailable struct{}
func (*sourceBackendAnnotationValuesUnavailable) Error() string {
    return "unresolved backend-annotation values source Vector representation"
}
func (v SourceBackendAnnotationValuesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceBackendAnnotationValuesUnavailable{}) }
    return v.cell
}
func NewSourceBackendAnnotationValuesVectorFromBuilderResult(values []string) SourceBackendAnnotationValuesVector {
    if len(values)==0 { return SourceBackendAnnotationValuesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) { panic(&sourceBackendAnnotationValuesUnavailable{}) }
    elems:=make([]any,len(values))
    for i,value:=range values { elems[i]=value }
    return SourceBackendAnnotationValuesVector{cell:&sourceAstVectorCell{elements:elems}}
}
func NewSourceBackendAnnotationValuesVectorFromMapped(values []string) SourceBackendAnnotationValuesVector {
    return NewSourceBackendAnnotationValuesVectorFromBuilderResult(values)
}
func (v SourceBackendAnnotationValuesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceBackendAnnotationValuesVector) Values() []string {
    elems:=v.sourceCell().elements
    if len(elems)==0 { return nil }
    result:=make([]string,len(elems))
    for i,elem:=range elems {
        value,ok:=elem.(string)
        if !ok { panic(&sourceBackendAnnotationValuesUnavailable{}) }
        result[i]=value
    }
    return result
}
func SourceBackendAnnotationValuesVectorElements(v any) ([]string,bool) {
    vector,ok:=v.(SourceBackendAnnotationValuesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
func (SourceBackendAnnotationValuesVector) SourceAstVectorPositionKey() {}


// The selected desugar constructor retains this concrete carrier value,
// which retains the actual original private sourceAstVectorCell. This
// marker/validation does not read elements or mint another Vector.
func(SourceBackendAnnotationValuesVector) IsSourceBackendAnnotationValuesVector(){}
func(v SourceBackendAnnotationValuesVector) SourceBackendAnnotationValuesBound()bool{return v.cell!=nil}


// Only actual instances of this retained frontend Vector class can be
// compared for source reference identity. The private original cell is
// shared by value projections, including canonical Vector0.
func(v SourceBackendAnnotationValuesVector) SameSourceBackendAnnotationValues(other util.SourceBackendAnnotationValues)(bool,bool){
    w,ok:=other.(SourceBackendAnnotationValuesVector)
    if !ok||v.cell==nil||w.cell==nil{return false,false}
    return v.cell==w.cell,true
}

// Ordered value occurrence access for a selected source Vector.map
// consumer. Does not create a Vector or expose the backing cell.
func(v SourceBackendAnnotationValuesVector) SourceBackendAnnotationValueAt(i int)(string,bool){
    if v.cell==nil||i<0||i>=len(v.cell.elements){return "",false}
    value,ok:=v.cell.elements[i].(string)
    return value,ok
}
