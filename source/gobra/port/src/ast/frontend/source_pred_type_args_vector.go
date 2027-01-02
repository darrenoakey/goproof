// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala1379, ParseTreeTranslator.scala651–663,
// Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// The mapped predicate-type argument Vector is not itself positioned.
package frontend

type SourcePredTypeArgsVector struct {
    cell *sourceAstVectorCell
}

type sourcePredTypeArgsVectorRepresentationUnavailable struct{}
func (*sourcePredTypeArgsVectorRepresentationUnavailable) Error() string {
    return "unresolved predicate-type arguments source Vector representation"
}
func (v SourcePredTypeArgsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourcePredTypeArgsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual asScala.toVector.map result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourcePredTypeArgsVectorResult(values []PType) SourcePredTypeArgsVector {
    if len(values)==0 { return SourcePredTypeArgsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourcePredTypeArgsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourcePredTypeArgsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourcePredTypeArgsVectorFromMapped(values []PType) SourcePredTypeArgsVector {
    return newSourcePredTypeArgsVectorResult(values)
}
func NewSourcePredTypeArgsVectorFromBuilderResult(values []PType) SourcePredTypeArgsVector {
    return newSourcePredTypeArgsVectorResult(values)
}
func (v SourcePredTypeArgsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourcePredTypeArgsVector) Values() []PType {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PType,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PType)
        if !ok { panic(&sourcePredTypeArgsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourcePredTypeArgsVectorElements(v any) ([]PType,bool) {
    vector,ok:=v.(SourcePredTypeArgsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
