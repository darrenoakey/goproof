// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Ast.scala289, ParseTreeTranslator.scala2037–2041,2050–2057,2624–2628:
// retain the range-positioned mapped type vector; an appended nil produces
// a fresh unpositioned widened vector. Empty source vectors share Vector0.
package frontend

type SourceTypeSwitchCaseLeftVector struct { cell *sourceAstVectorCell }
type sourceTypeSwitchCaseLeftUnavailable struct{}
func (*sourceTypeSwitchCaseLeftUnavailable) Error() string {
    return "unresolved type-switch case source Vector representation"
}
func (v SourceTypeSwitchCaseLeftVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceTypeSwitchCaseLeftUnavailable{}) }
    return v.cell
}
func NewSourceTypeSwitchCaseLeftVectorFromBuilderResult(values []PExpressionOrType) SourceTypeSwitchCaseLeftVector {
    if len(values)==0 { return SourceTypeSwitchCaseLeftVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) { panic(&sourceTypeSwitchCaseLeftUnavailable{}) }
    elems:=make([]any,len(values))
    for i,v:=range values { elems[i]=v }
    return SourceTypeSwitchCaseLeftVector{cell:&sourceAstVectorCell{elements:elems}}
}
func (v SourceTypeSwitchCaseLeftVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceTypeSwitchCaseLeftVector) At(i int) PExpressionOrType {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(PExpressionOrType)
    if !ok { panic(&sourceTypeSwitchCaseLeftUnavailable{}) }
    return value
}
func (v SourceTypeSwitchCaseLeftVector) Values() []PExpressionOrType {
    if v.Len()==0 { return nil }
    result:=make([]PExpressionOrType,v.Len())
    for i:=range result { result[i]=v.At(i) }
    return result
}
func SourceTypeSwitchCaseLeftVectorElements(v any) ([]PExpressionOrType,bool) {
    vector,ok:=v.(SourceTypeSwitchCaseLeftVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
func (SourceTypeSwitchCaseLeftVector) SourceAstVectorPositionKey() {}
