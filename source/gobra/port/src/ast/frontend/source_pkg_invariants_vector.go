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

type SourcePkgInvariantsVector struct {
    cell *sourceAstVectorCell
}

type sourcePkgInvariantsVectorRepresentationUnavailable struct{}
func (*sourcePkgInvariantsVectorRepresentationUnavailable) Error() string {
    return "unresolved package invariants source Vector representation"
}
func (v SourcePkgInvariantsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourcePkgInvariantsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual visitListNode and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourcePkgInvariantsVectorResult(values []*PPkgInvariant) SourcePkgInvariantsVector {
    if len(values)==0 { return SourcePkgInvariantsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourcePkgInvariantsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourcePkgInvariantsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourcePkgInvariantsVectorFromMapped(values []*PPkgInvariant) SourcePkgInvariantsVector {
    return newSourcePkgInvariantsVectorResult(values)
}
func NewSourcePkgInvariantsVectorFromBuilderResult(values []*PPkgInvariant) SourcePkgInvariantsVector {
    return newSourcePkgInvariantsVectorResult(values)
}
func (v SourcePkgInvariantsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourcePkgInvariantsVector) At(i int) *PPkgInvariant {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PPkgInvariant)
    if !ok { panic(&sourcePkgInvariantsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourcePkgInvariantsVector) Values() []*PPkgInvariant {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PPkgInvariant,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PPkgInvariant)
        if !ok { panic(&sourcePkgInvariantsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourcePkgInvariantsVectorElements(v any) ([]*PPkgInvariant,bool) {
    vector,ok:=v.(SourcePkgInvariantsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourcePkgInvariantsVector) SourceAstVectorPositionKey() {}
