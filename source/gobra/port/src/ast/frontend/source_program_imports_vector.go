// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Gobra Ast.scala56–67, ParseTreeTranslator.scala
// 2401–2417,2453–2500,2624–2628; Parser.scala458–464,508–512,616–631;
// Scala 2.13.18 Vector.scala and Kiama RewriterCore.scala676–695.
// The same typed vector represents import declaration results and the
// final unpositioned PProgram/PPreamble flatMap result. visitListNode
// positions its nonempty intermediate, while the replacement map and
// final flatten are fresh unpositioned vectors.
package frontend

type SourceProgramImportsVector struct {
    cell *sourceAstVectorCell
}

type sourceProgramImportsVectorRepresentationUnavailable struct{}
func (*sourceProgramImportsVectorRepresentationUnavailable) Error() string {
    return "unresolved program imports source Vector representation"
}
func (v SourceProgramImportsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceProgramImportsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual visitListNode/map/flatMap and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceProgramImportsVectorResult(values []PImport) SourceProgramImportsVector {
    if len(values)==0 { return SourceProgramImportsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceProgramImportsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceProgramImportsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceProgramImportsVectorFromMapped(values []PImport) SourceProgramImportsVector {
    return newSourceProgramImportsVectorResult(values)
}
func NewSourceProgramImportsVectorFromBuilderResult(values []PImport) SourceProgramImportsVector {
    return newSourceProgramImportsVectorResult(values)
}
func (v SourceProgramImportsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceProgramImportsVector) At(i int) PImport {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(PImport)
    if !ok { panic(&sourceProgramImportsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceProgramImportsVector) Values() []PImport {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PImport,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PImport)
        if !ok { panic(&sourceProgramImportsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceProgramImportsVectorElements(v any) ([]PImport,bool) {
    vector,ok:=v.(SourceProgramImportsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourceProgramImportsVector) SourceAstVectorPositionKey() {}
