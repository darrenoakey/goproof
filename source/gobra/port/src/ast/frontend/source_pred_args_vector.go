// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala643, ParseTreeTranslator.scala
// (1427–1435), Parser.scala605–608, Kiama Comparison.scala26–44
// and RewriterCore.scala676–695. Only the actual PPredConstructor.Args
// Vector of retained expression Options is represented.
package frontend

type SourcePredArgsVector struct {
    cell *sourceAstVectorCell
}

type sourcePredArgsVectorRepresentationUnavailable struct{}
func (*sourcePredArgsVectorRepresentationUnavailable) Error() string {
    return "unresolved predicate-argument source Vector representation"
}
func (v SourcePredArgsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourcePredArgsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual predicate-argument maps and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourcePredArgsVectorResult(values []SourceAstOption[PExpression]) SourcePredArgsVector {
    if len(values)==0 { return SourcePredArgsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourcePredArgsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourcePredArgsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourcePredArgsVectorFromMapped(values []SourceAstOption[PExpression]) SourcePredArgsVector {
    return newSourcePredArgsVectorResult(values)
}
func NewSourcePredArgsVectorFromBuilderResult(values []SourceAstOption[PExpression]) SourcePredArgsVector {
    return newSourcePredArgsVectorResult(values)
}
func (v SourcePredArgsVector) Len() int { return len(v.sourceCell().elements) }
// Actual indexed access in typed consumers is guarded by Len.
func (v SourcePredArgsVector) At(i int) SourceAstOption[PExpression] {
    value,ok:=v.sourceCell().elements[i].(SourceAstOption[PExpression])
    if !ok { panic(&sourcePredArgsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourcePredArgsVector) Values() []SourceAstOption[PExpression] {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]SourceAstOption[PExpression],len(elements))
    for i,element:=range elements {
        value,ok:=element.(SourceAstOption[PExpression])
        if !ok { panic(&sourcePredArgsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourcePredArgsVectorElements(v any) ([]SourceAstOption[PExpression],bool) {
    vector,ok:=v.(SourcePredArgsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
