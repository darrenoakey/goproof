// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala1133/1135, ParseTreeTranslator.scala
// (1562–1569, 1689–1690, 2624–2628), Kiama Comparison.scala26–44
// and RewriterCore.scala676–695. Only the concrete PForall/PExists
// trigger-list Vector is represented, not the bound variable Vector.
package frontend

type SourceTriggerListVector struct {
    cell *sourceAstVectorCell
}

type sourceTriggerListVectorRepresentationUnavailable struct{}
func (*sourceTriggerListVectorRepresentationUnavailable) Error() string {
    return "unresolved quantifier trigger-list source Vector representation"
}
func (v SourceTriggerListVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceTriggerListVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual visitListNode mapped non-Vector view and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceTriggerListVectorResult(values []*PTrigger) SourceTriggerListVector {
    if len(values)==0 { return SourceTriggerListVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceTriggerListVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceTriggerListVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceTriggerListVectorFromVisited(values []*PTrigger) SourceTriggerListVector {
    return newSourceTriggerListVectorResult(values)
}
func NewSourceTriggerListVectorFromBuilderResult(values []*PTrigger) SourceTriggerListVector {
    return newSourceTriggerListVectorResult(values)
}
func (v SourceTriggerListVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceTriggerListVector) Values() []*PTrigger {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PTrigger,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PTrigger)
        if !ok { panic(&sourceTriggerListVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceTriggerListVectorElements(v any) ([]*PTrigger,bool) {
    vector,ok:=v.(SourceTriggerListVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

// Selected actual indexed occurrence from this retained source cell;
// this does not establish any new source collection identity.
func(v SourceTriggerListVector) At(i int)*PTrigger{
    raw:=v.sourceCell().elements[i]
    if raw==nil{return nil}
    value,ok:=raw.(*PTrigger)
    if !ok{panic(&sourceTriggerListVectorRepresentationUnavailable{})}
    return value
}
