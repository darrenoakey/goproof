// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Ast.scala923–943, ParseTreeTranslator.scala930–961: the three
// concrete function-spec vectors are unpositioned partitionMap/map
// results with fresh nonempty identities and the shared Vector0.
package frontend

type sourceFunctionSpecVector[T PNode] struct { cell *sourceAstVectorCell }

type SourceFunctionSpecClausesVector = sourceFunctionSpecVector[PFunctionSpecClause]
type SourceFunctionSpecMeasuresVector = sourceFunctionSpecVector[PTerminationMeasure]
type SourceFunctionSpecAnnotationsVector = sourceFunctionSpecVector[*PBackendAnnotation]

type sourceFunctionSpecVectorUnavailable struct{}
func (*sourceFunctionSpecVectorUnavailable) Error() string {
    return "unresolved function-spec source Vector representation"
}
func (v sourceFunctionSpecVector[T]) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceFunctionSpecVectorUnavailable{}) }
    return v.cell
}
func newSourceFunctionSpecVectorResult[T PNode](values []T) sourceFunctionSpecVector[T] {
    if len(values)==0 { return sourceFunctionSpecVector[T]{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) { panic(&sourceFunctionSpecVectorUnavailable{}) }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return sourceFunctionSpecVector[T]{cell:&sourceAstVectorCell{elements:elements}}
}
func (v sourceFunctionSpecVector[T]) Len() int { return len(v.sourceCell().elements) }
func (v sourceFunctionSpecVector[T]) At(i int) T {
    elem:=v.sourceCell().elements[i]
    if elem==nil{var zero T;return zero}
    value,ok:=elem.(T)
    if !ok{panic(&sourceFunctionSpecVectorUnavailable{})}
    return value
}
func (v sourceFunctionSpecVector[T]) Values() []T {
    elems:=v.sourceCell().elements
    if len(elems)==0 { return nil }
    result:=make([]T,len(elems))
    for i,elem:=range elems {
        if elem==nil { continue }
        value,ok:=elem.(T)
        if !ok { panic(&sourceFunctionSpecVectorUnavailable{}) }
        result[i]=value
    }
    return result
}
func (sourceFunctionSpecVector[T]) SourceAstVectorPositionKey() {}

func NewSourceFunctionSpecClausesVectorFromBuilderResult(values []PFunctionSpecClause) SourceFunctionSpecClausesVector {
    return newSourceFunctionSpecVectorResult(values)
}
func SourceFunctionSpecClausesVectorElements(v any) ([]PFunctionSpecClause,bool) {
    vector,ok:=v.(SourceFunctionSpecClausesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func NewSourceFunctionSpecMeasuresVectorFromBuilderResult(values []PTerminationMeasure) SourceFunctionSpecMeasuresVector {
    return newSourceFunctionSpecVectorResult(values)
}
func SourceFunctionSpecMeasuresVectorElements(v any) ([]PTerminationMeasure,bool) {
    vector,ok:=v.(SourceFunctionSpecMeasuresVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func NewSourceFunctionSpecAnnotationsVectorFromBuilderResult(values []*PBackendAnnotation) SourceFunctionSpecAnnotationsVector {
    return newSourceFunctionSpecVectorResult(values)
}
func SourceFunctionSpecAnnotationsVectorElements(v any) ([]*PBackendAnnotation,bool) {
    vector,ok:=v.(SourceFunctionSpecAnnotationsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func NewEmptyPFunctionSpec() *PFunctionSpec {
    return Init(&PFunctionSpec{
        Clauses:NewSourceFunctionSpecClausesVectorFromBuilderResult(nil),
        TerminationMeasures:NewSourceFunctionSpecMeasuresVectorFromBuilderResult(nil),
        BackendAnnotations:NewSourceFunctionSpecAnnotationsVectorFromBuilderResult(nil),
    })
}
