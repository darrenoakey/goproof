// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala1091, ParseTreeTranslator.scala623–645
// and Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// The present matchPatternList maps pattern children in order and positions
// that actual Vector at its context. Absent list uses shared Vector0.
package frontend

type SourceMatchPatternVector struct {
    cell *sourceAstVectorCell
}

type sourceMatchPatternVectorRepresentationUnavailable struct{}
func (*sourceMatchPatternVectorRepresentationUnavailable) Error() string {
    return "unresolved match pattern source Vector representation"
}
func (v SourceMatchPatternVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceMatchPatternVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual matchPatternList mapped result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceMatchPatternVectorResult(values []PMatchPattern) SourceMatchPatternVector {
    if len(values)==0 { return SourceMatchPatternVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceMatchPatternVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceMatchPatternVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceMatchPatternVectorFromMapped(values []PMatchPattern) SourceMatchPatternVector {
    return newSourceMatchPatternVectorResult(values)
}
func NewSourceMatchPatternVectorFromBuilderResult(values []PMatchPattern) SourceMatchPatternVector {
    return newSourceMatchPatternVectorResult(values)
}
func (v SourceMatchPatternVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceMatchPatternVector) At(i int) PMatchPattern {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(PMatchPattern)
    if !ok { panic(&sourceMatchPatternVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceMatchPatternVector) Values() []PMatchPattern {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PMatchPattern,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PMatchPattern)
        if !ok { panic(&sourceMatchPatternVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceMatchPatternVectorElements(v any) ([]PMatchPattern,bool) {
    vector,ok:=v.(SourceMatchPatternVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
