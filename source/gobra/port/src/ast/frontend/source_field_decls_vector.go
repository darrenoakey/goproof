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

type SourceFieldDeclsVector struct {
    cell *sourceAstVectorCell
}

type sourceFieldDeclsVectorRepresentationUnavailable struct{}
func (*sourceFieldDeclsVectorRepresentationUnavailable) Error() string {
    return "unresolved field declarations source Vector representation"
}
func (v SourceFieldDeclsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceFieldDeclsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual mapped/flattened results and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceFieldDeclsVectorResult(values []*PFieldDecl) SourceFieldDeclsVector {
    if len(values)==0 { return SourceFieldDeclsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceFieldDeclsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceFieldDeclsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceFieldDeclsVectorFromMapped(values []*PFieldDecl) SourceFieldDeclsVector {
    return newSourceFieldDeclsVectorResult(values)
}
func NewSourceFieldDeclsVectorFromBuilderResult(values []*PFieldDecl) SourceFieldDeclsVector {
    return newSourceFieldDeclsVectorResult(values)
}
func (v SourceFieldDeclsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceFieldDeclsVector) At(i int) *PFieldDecl {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PFieldDecl)
    if !ok { panic(&sourceFieldDeclsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceFieldDeclsVector) Values() []*PFieldDecl {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PFieldDecl,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PFieldDecl)
        if !ok { panic(&sourceFieldDeclsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceFieldDeclsVectorElements(v any) ([]*PFieldDecl,bool) {
    vector,ok:=v.(SourceFieldDeclsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourceFieldDeclsVector) SourceAstVectorPositionKey() {}
