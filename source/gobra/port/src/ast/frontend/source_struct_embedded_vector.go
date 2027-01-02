// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala745–748; Scala 2.13.18 StrictOptimizedIterableOps.collect.
// The actual nonempty embedded collect is unpositioned and fresh at
// initial lazy evaluation; the field remains on its existing lazy owner.
package frontend

type SourceStructEmbeddedVector struct {
    cell *sourceAstVectorCell
}

type sourceStructEmbeddedVectorRepresentationUnavailable struct{}
func (*sourceStructEmbeddedVectorRepresentationUnavailable) Error() string {
    return "unresolved struct embedded declarations source Vector representation"
}
func (v SourceStructEmbeddedVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceStructEmbeddedVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual collect and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceStructEmbeddedVectorResult(values []*PEmbeddedDecl) SourceStructEmbeddedVector {
    if len(values)==0 { return SourceStructEmbeddedVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceStructEmbeddedVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceStructEmbeddedVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceStructEmbeddedVectorFromMapped(values []*PEmbeddedDecl) SourceStructEmbeddedVector {
    return newSourceStructEmbeddedVectorResult(values)
}
func NewSourceStructEmbeddedVectorFromBuilderResult(values []*PEmbeddedDecl) SourceStructEmbeddedVector {
    return newSourceStructEmbeddedVectorResult(values)
}
func (v SourceStructEmbeddedVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceStructEmbeddedVector) At(i int) *PEmbeddedDecl {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PEmbeddedDecl)
    if !ok { panic(&sourceStructEmbeddedVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceStructEmbeddedVector) Values() []*PEmbeddedDecl {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PEmbeddedDecl,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PEmbeddedDecl)
        if !ok { panic(&sourceStructEmbeddedVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceStructEmbeddedVectorElements(v any) ([]*PEmbeddedDecl,bool) {
    vector,ok:=v.(SourceStructEmbeddedVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourceStructEmbeddedVector) SourceAstVectorPositionKey() {}

// The intermediate collected Vector[Vector[PFieldDecl]] is private to
// Fields. The collect builder completes before flatten observes any group.
type sourceStructFieldGroupsVector struct { cell *sourceAstVectorCell }
func sourceStructFieldGroupsCollectResult(groups []SourceFieldDeclsVector) sourceStructFieldGroupsVector {
    if len(groups)==0 { return sourceStructFieldGroupsVector{cell:sourceAstVector0} }
    if int64(len(groups))>int64(1<<31-1) { panic(&sourceStructEmbeddedVectorRepresentationUnavailable{}) }
    elements:=make([]any,len(groups))
    for i,group:=range groups { elements[i]=group }
    return sourceStructFieldGroupsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func (v sourceStructFieldGroupsVector) flatten() SourceFieldDeclsVector {
    var flat []*PFieldDecl
    for _,element:=range v.cell.elements {
        group,ok:=element.(SourceFieldDeclsVector)
        if !ok { panic(&sourceStructEmbeddedVectorRepresentationUnavailable{}) }
        flat=append(flat,group.Values()...)
    }
    return NewSourceFieldDeclsVectorFromBuilderResult(flat)
}
