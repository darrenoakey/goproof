// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala1133/1135, ParseTreeTranslator.scala
// (1562–1569, 1666–1669, 1677–1680), Kiama Comparison.scala26–44
// and RewriterCore.scala676–695. Only the concrete PForall/PExists
// bound-variable Vector is represented, not the outer trigger-list Vector.
package frontend

type SourceBoundVariablesVector struct {
    cell *sourceAstVectorCell
}

type sourceBoundVariablesVectorRepresentationUnavailable struct{}
func (*sourceBoundVariablesVectorRepresentationUnavailable) Error() string {
    return "unresolved quantifier bound-variable source Vector representation"
}
func (v SourceBoundVariablesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceBoundVariablesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual bound-variable declaration map, flatten builder and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceBoundVariablesVectorResult(values []*PBoundVariable) SourceBoundVariablesVector {
    if len(values)==0 { return SourceBoundVariablesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceBoundVariablesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceBoundVariablesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceBoundVariablesVectorFromMapped(values []*PBoundVariable) SourceBoundVariablesVector {
    return newSourceBoundVariablesVectorResult(values)
}
func NewSourceBoundVariablesVectorFromBuilderResult(values []*PBoundVariable) SourceBoundVariablesVector {
    return newSourceBoundVariablesVectorResult(values)
}
func (v SourceBoundVariablesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceBoundVariablesVector) Values() []*PBoundVariable {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PBoundVariable,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PBoundVariable)
        if !ok { panic(&sourceBoundVariablesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceBoundVariablesVectorElements(v any) ([]*PBoundVariable,bool) {
    vector,ok:=v.(SourceBoundVariablesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

// Selected actual indexed occurrence from this retained source cell;
// this does not establish any new source collection identity.
func(v SourceBoundVariablesVector) At(i int)*PBoundVariable{
    raw:=v.sourceCell().elements[i]
    if raw==nil{return nil}
    value,ok:=raw.(*PBoundVariable)
    if !ok{panic(&sourceBoundVariablesVectorRepresentationUnavailable{})}
    return value
}
