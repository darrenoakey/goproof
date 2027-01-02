// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Gobra Ast.scala56–67,
// ParseTreeTranslator.scala2401–2417,2624–2628; Scala 2.13.18
// Vector.scala and Kiama RewriterCore.scala676–695.
// PProgram and PPreamble share the exact typed vector view. The actual
// visitListNode result is positioned at head start and last finish only
// when nonempty, and the positionedProgram copy retains its original cell.
package frontend

type SourceFriendPkgDeclsVector struct {
    cell *sourceAstVectorCell
}

type sourceFriendPkgDeclsVectorRepresentationUnavailable struct{}
func (*sourceFriendPkgDeclsVectorRepresentationUnavailable) Error() string {
    return "unresolved friend package declarations source Vector representation"
}
func (v SourceFriendPkgDeclsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceFriendPkgDeclsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual visitListNode and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceFriendPkgDeclsVectorResult(values []*PFriendPkgDecl) SourceFriendPkgDeclsVector {
    if len(values)==0 { return SourceFriendPkgDeclsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceFriendPkgDeclsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceFriendPkgDeclsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceFriendPkgDeclsVectorFromMapped(values []*PFriendPkgDecl) SourceFriendPkgDeclsVector {
    return newSourceFriendPkgDeclsVectorResult(values)
}
func NewSourceFriendPkgDeclsVectorFromBuilderResult(values []*PFriendPkgDecl) SourceFriendPkgDeclsVector {
    return newSourceFriendPkgDeclsVectorResult(values)
}
func (v SourceFriendPkgDeclsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceFriendPkgDeclsVector) At(i int) *PFriendPkgDecl {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PFriendPkgDecl)
    if !ok { panic(&sourceFriendPkgDeclsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceFriendPkgDeclsVector) Values() []*PFriendPkgDecl {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PFriendPkgDecl,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PFriendPkgDecl)
        if !ok { panic(&sourceFriendPkgDeclsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceFriendPkgDeclsVectorElements(v any) ([]*PFriendPkgDecl,bool) {
    vector,ok:=v.(SourceFriendPkgDeclsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourceFriendPkgDeclsVector) SourceAstVectorPositionKey() {}
