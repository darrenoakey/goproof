// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (355, 412,
// 493, 607, 744, 902, 1081, 1891–1977), Gobra Ast.scala1390,
// ParseTreeTranslator.scala1700, Kiama Comparison.scala26–44 and
// RewriterCore.scala676–695. This is only PTrigger.exps, not the
// enclosing quantifier's Vector of triggers.
package frontend

type SourceTriggerExpressionsVector struct {
    cell *sourceAstVectorCell
}

type sourceTriggerExpressionsVectorRepresentationUnavailable struct{}
func (*sourceTriggerExpressionsVectorRepresentationUnavailable) Error() string {
    return "unresolved trigger-expression source Vector representation"
}
func (v SourceTriggerExpressionsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceTriggerExpressionsVectorRepresentationUnavailable{}) }
    return v.cell
}

// The parser maps its token vector to visited expressions; Vector0.map
// returns Vector0, and each nonempty concrete Vector.map allocates a fresh
// result. The changed allIterable builder result has the same occurrence
// law. No generic existing-Vector conversion is represented here.
func newSourceTriggerExpressionsVectorResult(values []PExpression) SourceTriggerExpressionsVector {
    if len(values)==0 { return SourceTriggerExpressionsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceTriggerExpressionsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceTriggerExpressionsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceTriggerExpressionsVectorFromMapped(values []PExpression) SourceTriggerExpressionsVector {
    return newSourceTriggerExpressionsVectorResult(values)
}
func NewSourceTriggerExpressionsVectorFromBuilderResult(values []PExpression) SourceTriggerExpressionsVector {
    return newSourceTriggerExpressionsVectorResult(values)
}
func (v SourceTriggerExpressionsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceTriggerExpressionsVector) Values() []PExpression {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PExpression,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PExpression)
        if !ok { panic(&sourceTriggerExpressionsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceTriggerExpressionsVectorElements(v any) ([]PExpression,bool) {
    vector,ok:=v.(SourceTriggerExpressionsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
