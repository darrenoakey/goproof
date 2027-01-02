// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Gobra Ast.scala45–51, Parser.scala
// 309–355,458–467,508–515,616–633; Scala 2.13.18 Vector.scala and
// Kiama RewriterCore.scala676–695. PPackage retains the actual
// unpositioned successful-program partition result, then each new
// unpositioned program map. Imports and Declarations lazy ABI is separate.
package frontend

type SourcePackageProgramsVector struct {
    cell *sourceAstVectorCell
}

type sourcePackageProgramsVectorRepresentationUnavailable struct{}
func (*sourcePackageProgramsVectorRepresentationUnavailable) Error() string {
    return "unresolved package programs source Vector representation"
}
func (v SourcePackageProgramsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourcePackageProgramsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual partitionMap/program maps and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourcePackageProgramsVectorResult(values []*PProgram) SourcePackageProgramsVector {
    if len(values)==0 { return SourcePackageProgramsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourcePackageProgramsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourcePackageProgramsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourcePackageProgramsVectorFromMapped(values []*PProgram) SourcePackageProgramsVector {
    return newSourcePackageProgramsVectorResult(values)
}
func NewSourcePackageProgramsVectorFromBuilderResult(values []*PProgram) SourcePackageProgramsVector {
    return newSourcePackageProgramsVectorResult(values)
}
func (v SourcePackageProgramsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourcePackageProgramsVector) At(i int) *PProgram {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PProgram)
    if !ok { panic(&sourcePackageProgramsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourcePackageProgramsVector) Values() []*PProgram {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PProgram,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PProgram)
        if !ok { panic(&sourcePackageProgramsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourcePackageProgramsVectorElements(v any) ([]*PProgram,bool) {
    vector,ok:=v.(SourcePackageProgramsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourcePackageProgramsVector) SourceAstVectorPositionKey() {}
