// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala908, ParseTreeTranslator.scala
// (865–869, 2123–2131), Kiama Comparison.scala26–44
// and RewriterCore.scala676–695. PTupleTerminationMeasure.Tuple, PMake.Args,
// PInvoke.Args, PReturn.Exps and PExprSwitchCase.Left admit the same source expression Vector. Actual
// expression-list results retain context positions; mapped or builder results may be unpositioned.
package frontend

// The PMake expression-list result is the same actual source Vector type.
type SourceMakeArgsVector = SourceMeasureTupleVector
func NewSourceMakeArgsVectorFromMapped(values []PExpression) SourceMakeArgsVector {
    return newSourceMeasureTupleVectorResult(values)
}
type SourceMeasureTupleVector struct {
    cell *sourceAstVectorCell
}

type sourceMeasureTupleVectorRepresentationUnavailable struct{}
func (*sourceMeasureTupleVectorRepresentationUnavailable) Error() string {
    return "unresolved termination-measure tuple source Vector representation"
}
func (v SourceMeasureTupleVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceMeasureTupleVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual expression-list map and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceMeasureTupleVectorResult(values []PExpression) SourceMeasureTupleVector {
    if len(values)==0 { return SourceMeasureTupleVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceMeasureTupleVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceMeasureTupleVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceMeasureTupleVectorFromMapped(values []PExpression) SourceMeasureTupleVector {
    return newSourceMeasureTupleVectorResult(values)
}
func NewSourceMeasureTupleVectorFromBuilderResult(values []PExpression) SourceMeasureTupleVector {
    return newSourceMeasureTupleVectorResult(values)
}
func (v SourceMeasureTupleVector) Len() int { return len(v.sourceCell().elements) }
// Actual indexed reads are guarded by the source length conditions.
func (v SourceMeasureTupleVector) At(i int) PExpression {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(PExpression)
    if !ok { panic(&sourceMeasureTupleVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceMeasureTupleVector) Values() []PExpression {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PExpression,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PExpression)
        if !ok { panic(&sourceMeasureTupleVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceMeasureTupleVectorElements(v any) ([]PExpression,bool) {
    vector,ok:=v.(SourceMeasureTupleVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

// Actual selected source Vector.filter: canonical empty and fully
// accepted Vector1 retain their occurrence; every BigVector path
// returns its own builder result. Each callback is evaluated once.
func(v SourceMeasureTupleVector)ScopedSourceFilter(keep func(PExpression)bool)SourceMeasureTupleVector{
    if keep==nil{panic(&sourceMeasureTupleVectorRepresentationUnavailable{})}
    values:=v.Values()
    accepted:=make([]PExpression,0,len(values))
    for _,value:=range values{if keep(value){accepted=append(accepted,value)}}
    if len(values)<=32&&len(accepted)==len(values){return v}
    return newSourceMeasureTupleVectorResult(accepted)
}
