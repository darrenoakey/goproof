// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala275–289, ParseTreeTranslator.scala1985–2027
// and Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// The original partitionMap visits each clause once, preserving order within
// each fresh nonempty result. Default blocks and case nodes are positioned;
// the Vectors themselves are unpositioned.
package frontend

type SourceExprSwitchCasesVector struct {
    cell *sourceAstVectorCell
}

type sourceExprSwitchCasesVectorRepresentationUnavailable struct{}
func (*sourceExprSwitchCasesVectorRepresentationUnavailable) Error() string {
    return "unresolved expression switch cases source Vector representation"
}
func (v SourceExprSwitchCasesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceExprSwitchCasesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual partitionMap result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceExprSwitchCasesVectorResult(values []*PExprSwitchCase) SourceExprSwitchCasesVector {
    if len(values)==0 { return SourceExprSwitchCasesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceExprSwitchCasesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceExprSwitchCasesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceExprSwitchCasesVectorFromMapped(values []*PExprSwitchCase) SourceExprSwitchCasesVector {
    return newSourceExprSwitchCasesVectorResult(values)
}
func NewSourceExprSwitchCasesVectorFromBuilderResult(values []*PExprSwitchCase) SourceExprSwitchCasesVector {
    return newSourceExprSwitchCasesVectorResult(values)
}
func (v SourceExprSwitchCasesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceExprSwitchCasesVector) At(i int) *PExprSwitchCase {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PExprSwitchCase)
    if !ok { panic(&sourceExprSwitchCasesVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceExprSwitchCasesVector) Values() []*PExprSwitchCase {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PExprSwitchCase,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PExprSwitchCase)
        if !ok { panic(&sourceExprSwitchCasesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceExprSwitchCasesVectorElements(v any) ([]*PExprSwitchCase,bool) {
    vector,ok:=v.(SourceExprSwitchCasesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
