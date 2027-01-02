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

type SourceTypeSwitchCasesVector struct {
    cell *sourceAstVectorCell
}

type sourceTypeSwitchCasesVectorRepresentationUnavailable struct{}
func (*sourceTypeSwitchCasesVectorRepresentationUnavailable) Error() string {
    return "unresolved type switch cases source Vector representation"
}
func (v SourceTypeSwitchCasesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceTypeSwitchCasesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual partitionMap result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceTypeSwitchCasesVectorResult(values []*PTypeSwitchCase) SourceTypeSwitchCasesVector {
    if len(values)==0 { return SourceTypeSwitchCasesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceTypeSwitchCasesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceTypeSwitchCasesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceTypeSwitchCasesVectorFromMapped(values []*PTypeSwitchCase) SourceTypeSwitchCasesVector {
    return newSourceTypeSwitchCasesVectorResult(values)
}
func NewSourceTypeSwitchCasesVectorFromBuilderResult(values []*PTypeSwitchCase) SourceTypeSwitchCasesVector {
    return newSourceTypeSwitchCasesVectorResult(values)
}
func (v SourceTypeSwitchCasesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceTypeSwitchCasesVector) At(i int) *PTypeSwitchCase {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PTypeSwitchCase)
    if !ok { panic(&sourceTypeSwitchCasesVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceTypeSwitchCasesVector) Values() []*PTypeSwitchCase {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PTypeSwitchCase,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PTypeSwitchCase)
        if !ok { panic(&sourceTypeSwitchCasesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceTypeSwitchCasesVectorElements(v any) ([]*PTypeSwitchCase,bool) {
    vector,ok:=v.(SourceTypeSwitchCasesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
