// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Gobra Ast.scala750–764,1364,
// ParseTreeTranslator.scala311–320,563–578, SymbolTable.scala305,
// Scala 2.13.18 Vector.scala and Kiama RewriterCore.scala676–695.
// Each ordinary, synthetic singleton, or named field map and the enclosing
// ADT field-group map retains its unpositioned actual Vector.
package frontend

type SourceAdtFieldGroupsVector struct {
    cell *sourceAstVectorCell
}

type sourceAdtFieldGroupsVectorRepresentationUnavailable struct{}
func (*sourceAdtFieldGroupsVectorRepresentationUnavailable) Error() string {
    return "unresolved ADT field groups source Vector representation"
}
func (v SourceAdtFieldGroupsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceAdtFieldGroupsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual mapped/flattened results and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceAdtFieldGroupsVectorResult(values []*PFieldDecls) SourceAdtFieldGroupsVector {
    if len(values)==0 { return SourceAdtFieldGroupsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceAdtFieldGroupsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceAdtFieldGroupsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceAdtFieldGroupsVectorFromMapped(values []*PFieldDecls) SourceAdtFieldGroupsVector {
    return newSourceAdtFieldGroupsVectorResult(values)
}
func NewSourceAdtFieldGroupsVectorFromBuilderResult(values []*PFieldDecls) SourceAdtFieldGroupsVector {
    return newSourceAdtFieldGroupsVectorResult(values)
}
func (v SourceAdtFieldGroupsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceAdtFieldGroupsVector) At(i int) *PFieldDecls {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PFieldDecls)
    if !ok { panic(&sourceAdtFieldGroupsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceAdtFieldGroupsVector) Values() []*PFieldDecls {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PFieldDecls,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PFieldDecls)
        if !ok { panic(&sourceAdtFieldGroupsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceAdtFieldGroupsVectorElements(v any) ([]*PFieldDecls,bool) {
    vector,ok:=v.(SourceAdtFieldGroupsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourceAdtFieldGroupsVector) SourceAstVectorPositionKey() {}
