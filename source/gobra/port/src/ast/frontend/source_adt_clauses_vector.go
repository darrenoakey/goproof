// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala1362, ParseTreeTranslator.scala557–560:
// retain the actual unpositioned mapped ADT-clause Vector.
package frontend

type SourceAdtClausesVector struct { cell *sourceAstVectorCell }
type sourceAdtClausesVectorUnavailable struct{}
func (*sourceAdtClausesVectorUnavailable) Error() string {
    return "unresolved ADT-clause source Vector representation"
}
func (v SourceAdtClausesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceAdtClausesVectorUnavailable{}) }
    return v.cell
}
func NewSourceAdtClausesVectorFromBuilderResult(values []*PAdtClause) SourceAdtClausesVector {
    if len(values)==0 { return SourceAdtClausesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) { panic(&sourceAdtClausesVectorUnavailable{}) }
    elems:=make([]any,len(values))
    for i,v:=range values { elems[i]=v }
    return SourceAdtClausesVector{cell:&sourceAstVectorCell{elements:elems}}
}
func NewSourceAdtClausesVectorFromMapped(values []*PAdtClause) SourceAdtClausesVector {
    return NewSourceAdtClausesVectorFromBuilderResult(values)
}
func (v SourceAdtClausesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceAdtClausesVector) Values() []*PAdtClause {
    elems:=v.sourceCell().elements
    if len(elems)==0 { return nil }
    result:=make([]*PAdtClause,len(elems))
    for i,elem:=range elems {
        if elem==nil { continue }
        value,ok:=elem.(*PAdtClause)
        if !ok { panic(&sourceAdtClausesVectorUnavailable{}) }
        result[i]=value
    }
    return result
}
func SourceAdtClausesVectorElements(v any) ([]*PAdtClause,bool) {
    vector,ok:=v.(SourceAdtClausesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
func (SourceAdtClausesVector) SourceAstVectorPositionKey() {}
