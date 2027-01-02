// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala177/269/297, ParseTreeTranslator.scala806–838:
// retain the actual unpositioned bool Vector produced by unzip, and
// synthetic addressability maps from the ghost separation printers.
package frontend

type SourceAddressabilityVector struct { cell *sourceAstVectorCell }
type sourceAddressabilityUnavailable struct{}
func (*sourceAddressabilityUnavailable) Error() string {
    return "unresolved addressability source Vector representation"
}
func (v SourceAddressabilityVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceAddressabilityUnavailable{}) }
    return v.cell
}
func NewSourceAddressabilityVectorFromBuilderResult(values []bool) SourceAddressabilityVector {
    if len(values)==0 { return SourceAddressabilityVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) { panic(&sourceAddressabilityUnavailable{}) }
    elems:=make([]any,len(values))
    for i,value:=range values { elems[i]=value }
    return SourceAddressabilityVector{cell:&sourceAstVectorCell{elements:elems}}
}
func NewSourceAddressabilityVectorFromMapped(values []bool) SourceAddressabilityVector {
    return NewSourceAddressabilityVectorFromBuilderResult(values)
}
func (v SourceAddressabilityVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceAddressabilityVector) At(i int) bool {
    value,ok:=v.sourceCell().elements[i].(bool)
    if !ok { panic(&sourceAddressabilityUnavailable{}) }
    return value
}
func (v SourceAddressabilityVector) Values() []bool {
    elems:=v.sourceCell().elements
    if len(elems)==0 { return nil }
    result:=make([]bool,len(elems))
    for i,elem:=range elems {
        value,ok:=elem.(bool)
        if !ok { panic(&sourceAddressabilityUnavailable{}) }
        result[i]=value
    }
    return result
}
func SourceAddressabilityVectorElements(v any) ([]bool,bool) {
    vector,ok:=v.(SourceAddressabilityVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
func (SourceAddressabilityVector) SourceAstVectorPositionKey() {}
