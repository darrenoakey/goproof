// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala59, ParseTreeTranslator.scala2401–2407 and Parser.scala464,
// 512,631: the final member flatMap result is unpositioned; import-only
// copies retain it; Kiama allIterable retains unchanged and rebuilds changed.
package frontend

type SourceProgramDeclarationsVector struct {
    cell *sourceAstVectorCell
}

type sourceProgramDeclarationsVectorRepresentationUnavailable struct{}
func (*sourceProgramDeclarationsVectorRepresentationUnavailable) Error() string {
    return "unresolved program declarations source Vector representation"
}
func (v SourceProgramDeclarationsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceProgramDeclarationsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual member flatMap and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceProgramDeclarationsVectorResult(values []PMember) SourceProgramDeclarationsVector {
    if len(values)==0 { return SourceProgramDeclarationsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceProgramDeclarationsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceProgramDeclarationsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceProgramDeclarationsVectorFromMapped(values []PMember) SourceProgramDeclarationsVector {
    return newSourceProgramDeclarationsVectorResult(values)
}
func NewSourceProgramDeclarationsVectorFromBuilderResult(values []PMember) SourceProgramDeclarationsVector {
    return newSourceProgramDeclarationsVectorResult(values)
}
func (v SourceProgramDeclarationsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceProgramDeclarationsVector) At(i int) PMember {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(PMember)
    if !ok { panic(&sourceProgramDeclarationsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceProgramDeclarationsVector) Values() []PMember {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PMember,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PMember)
        if !ok { panic(&sourceProgramDeclarationsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceProgramDeclarationsVectorElements(v any) ([]PMember,bool) {
    vector,ok:=v.(SourceProgramDeclarationsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourceProgramDeclarationsVector) SourceAstVectorPositionKey() {}
