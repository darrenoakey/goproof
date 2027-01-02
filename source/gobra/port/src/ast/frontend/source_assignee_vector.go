// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala240,295,314; ParseTreeTranslator.scala853–857,
// 1902,2104,2202. Retain the actual positioned assignee-list Vector.
package frontend

type SourceAssigneeVector struct { cell *sourceAstVectorCell }
type sourceAssigneeVectorUnavailable struct{}
func (*sourceAssigneeVectorUnavailable) Error() string {
    return "unresolved assignee source Vector representation"
}
func (v SourceAssigneeVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceAssigneeVectorUnavailable{}) }
    return v.cell
}
func NewSourceAssigneeVectorFromBuilderResult(values []PAssignee) SourceAssigneeVector {
    if len(values)==0 { return SourceAssigneeVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) { panic(&sourceAssigneeVectorUnavailable{}) }
    elems:=make([]any,len(values))
    for i,value:=range values { elems[i]=value }
    return SourceAssigneeVector{cell:&sourceAstVectorCell{elements:elems}}
}
func NewSourceAssigneeVectorFromMapped(values []PAssignee) SourceAssigneeVector {
    return NewSourceAssigneeVectorFromBuilderResult(values)
}
func (v SourceAssigneeVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceAssigneeVector) At(i int) PAssignee {
    elem:=v.sourceCell().elements[i]
    if elem==nil { return nil }
    value,ok:=elem.(PAssignee)
    if !ok { panic(&sourceAssigneeVectorUnavailable{}) }
    return value
}
func (v SourceAssigneeVector) Values() []PAssignee {
    if v.Len()==0 { return nil }
    result:=make([]PAssignee,v.Len())
    for i:=range result { result[i]=v.At(i) }
    return result
}
// The existing ghostless filter helper has already evaluated the predicate.
// Vector.filter returns the original Vector0/fully retained Vector1, but
// BigVector uses a fresh builder result even when every element survives.
func (v SourceAssigneeVector) FilterResult(values []PAssignee) SourceAssigneeVector {
    if v.Len()<=32 && len(values)==v.Len() { return v }
    return NewSourceAssigneeVectorFromBuilderResult(values)
}
func SourceAssigneeVectorElements(v any) ([]PAssignee,bool) {
    vector,ok:=v.(SourceAssigneeVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
func (SourceAssigneeVector) SourceAstVectorPositionKey() {}
