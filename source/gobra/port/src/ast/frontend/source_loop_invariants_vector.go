// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala958–961, ParseTreeTranslator.scala
// (2141–2145), GhostLessPrinter.scala55, Kiama Comparison.scala26–44
// and RewriterCore.scala676–695. Only the concrete PLoopSpec.Invariants
// expression Vector is represented.
package frontend

type SourceLoopInvariantsVector struct {
    cell *sourceAstVectorCell
}

type sourceLoopInvariantsVectorRepresentationUnavailable struct{}
func (*sourceLoopInvariantsVectorRepresentationUnavailable) Error() string {
    return "unresolved loop-invariant source Vector representation"
}
func (v SourceLoopInvariantsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceLoopInvariantsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual loop invariant map and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceLoopInvariantsVectorResult(values []PExpression) SourceLoopInvariantsVector {
    if len(values)==0 { return SourceLoopInvariantsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceLoopInvariantsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceLoopInvariantsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceLoopInvariantsVectorFromMapped(values []PExpression) SourceLoopInvariantsVector {
    return newSourceLoopInvariantsVectorResult(values)
}
func NewSourceLoopInvariantsVectorFromBuilderResult(values []PExpression) SourceLoopInvariantsVector {
    return newSourceLoopInvariantsVectorResult(values)
}
func (v SourceLoopInvariantsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceLoopInvariantsVector) Values() []PExpression {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PExpression,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PExpression)
        if !ok { panic(&sourceLoopInvariantsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceLoopInvariantsVectorElements(v any) ([]PExpression,bool) {
    vector,ok:=v.(SourceLoopInvariantsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
