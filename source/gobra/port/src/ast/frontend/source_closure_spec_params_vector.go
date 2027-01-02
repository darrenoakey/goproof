// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala483, ParseTreeTranslator.scala
// (1288–1305), Kiama Comparison.scala26–44
// and RewriterCore.scala676–695. Only the concrete PClosureSpecInstance.Params
// keyed-element Vector is represented; derived val vectors remain separate.
package frontend

type SourceClosureSpecParamsVector struct {
    cell *sourceAstVectorCell
}

type sourceClosureSpecParamsVectorRepresentationUnavailable struct{}
func (*sourceClosureSpecParamsVectorRepresentationUnavailable) Error() string {
    return "unresolved closure-spec parameter source Vector representation"
}
func (v SourceClosureSpecParamsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceClosureSpecParamsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual closure parameter collect/singleton and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceClosureSpecParamsVectorResult(values []*PKeyedElement) SourceClosureSpecParamsVector {
    if len(values)==0 { return SourceClosureSpecParamsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceClosureSpecParamsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceClosureSpecParamsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceClosureSpecParamsVectorFromMapped(values []*PKeyedElement) SourceClosureSpecParamsVector {
    return newSourceClosureSpecParamsVectorResult(values)
}
func NewSourceClosureSpecParamsVectorFromBuilderResult(values []*PKeyedElement) SourceClosureSpecParamsVector {
    return newSourceClosureSpecParamsVectorResult(values)
}
func (v SourceClosureSpecParamsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceClosureSpecParamsVector) At(i int) *PKeyedElement {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PKeyedElement)
    if !ok { panic(&sourceClosureSpecParamsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceClosureSpecParamsVector) Values() []*PKeyedElement {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PKeyedElement,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PKeyedElement)
        if !ok { panic(&sourceClosureSpecParamsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceClosureSpecParamsVectorElements(v any) ([]*PKeyedElement,bool) {
    vector,ok:=v.(SourceClosureSpecParamsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
