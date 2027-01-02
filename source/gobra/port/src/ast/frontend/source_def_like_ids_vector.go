// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala175/177, ParseTreeTranslator.scala103–115,751–814
// and Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// The identifier extractor maps identifiers in source order, then .toVector;
// final retained identifier Vector is unpositioned.
package frontend

type SourceDefLikeIDsVector struct {
    cell *sourceAstVectorCell
}

type sourceDefLikeIDsVectorRepresentationUnavailable struct{}
func (*sourceDefLikeIDsVectorRepresentationUnavailable) Error() string {
    return "unresolved definition identifiers source Vector representation"
}
func (v SourceDefLikeIDsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceDefLikeIDsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual identifier mapped result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceDefLikeIDsVectorResult(values []PDefLikeId) SourceDefLikeIDsVector {
    if len(values)==0 { return SourceDefLikeIDsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceDefLikeIDsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceDefLikeIDsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceDefLikeIDsVectorFromMapped(values []PDefLikeId) SourceDefLikeIDsVector {
    return newSourceDefLikeIDsVectorResult(values)
}
func NewSourceDefLikeIDsVectorFromBuilderResult(values []PDefLikeId) SourceDefLikeIDsVector {
    return newSourceDefLikeIDsVectorResult(values)
}
func (v SourceDefLikeIDsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceDefLikeIDsVector) At(i int) PDefLikeId {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(PDefLikeId)
    if !ok { panic(&sourceDefLikeIDsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceDefLikeIDsVector) Values() []PDefLikeId {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PDefLikeId,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PDefLikeId)
        if !ok { panic(&sourceDefLikeIDsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceDefLikeIDsVectorElements(v any) ([]PDefLikeId,bool) {
    vector,ok:=v.(SourceDefLikeIDsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
// Actual GhostLessPrinter source filter result after predicate evaluation.
func (v SourceDefLikeIDsVector) FilterResult(values []PDefLikeId) SourceDefLikeIDsVector {
    if v.Len()<=32 && len(values)==v.Len() { return v }
    return NewSourceDefLikeIDsVectorFromBuilderResult(values)
}
