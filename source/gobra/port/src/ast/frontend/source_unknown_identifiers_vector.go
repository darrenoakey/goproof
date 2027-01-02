// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala269,297,316; ParseTreeTranslator.scala111–128,813,2100,2208:
// retain the actual unpositioned identifier-extractor result, including
// covariant views over the same erased immutable source Vector cell.
package frontend

type sourceUnknownIdentifiersVector[T PUnkLikeId] struct { cell *sourceAstVectorCell }
type SourceUnkLikeIdVector = sourceUnknownIdentifiersVector[PUnkLikeId]
type SourceIdnUnkVector = sourceUnknownIdentifiersVector[*PIdnUnk]

type sourceUnknownIdentifiersVectorUnavailable struct{}
func (*sourceUnknownIdentifiersVectorUnavailable) Error() string {
    return "unresolved unknown-identifiers source Vector representation"
}
func (v sourceUnknownIdentifiersVector[T]) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceUnknownIdentifiersVectorUnavailable{}) }
    return v.cell
}
func newSourceUnknownIdentifiersVectorResult[T PUnkLikeId](values []T) sourceUnknownIdentifiersVector[T] {
    if len(values)==0 { return sourceUnknownIdentifiersVector[T]{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) { panic(&sourceUnknownIdentifiersVectorUnavailable{}) }
    elems:=make([]any,len(values))
    for i,value:=range values { elems[i]=value }
    return sourceUnknownIdentifiersVector[T]{cell:&sourceAstVectorCell{elements:elems}}
}
func (v sourceUnknownIdentifiersVector[T]) Len() int { return len(v.sourceCell().elements) }
func (v sourceUnknownIdentifiersVector[T]) At(i int) T {
    elem:=v.sourceCell().elements[i]
    if elem==nil { var zero T; return zero }
    value,ok:=elem.(T)
    if !ok { panic(&sourceUnknownIdentifiersVectorUnavailable{}) }
    return value
}
func (v sourceUnknownIdentifiersVector[T]) Values() []T {
    if v.Len()==0 { return nil }
    result:=make([]T,v.Len())
    for i:=range result { result[i]=v.At(i) }
    return result
}
func (sourceUnknownIdentifiersVector[T]) SourceAstVectorPositionKey() {}
func WidenSourceIdnUnkVector(v SourceIdnUnkVector) SourceUnkLikeIdVector {
    return SourceUnkLikeIdVector{cell:v.sourceCell()}
}
// Ghostless filter preserves Vector0/fully retained Vector1; BigVector
// always builds a fresh result. The caller already evaluated the predicate.
func (v sourceUnknownIdentifiersVector[T]) FilterResult(values []T) sourceUnknownIdentifiersVector[T] {
    if v.Len()<=32 && len(values)==v.Len() { return v }
    return newSourceUnknownIdentifiersVectorResult(values)
}

func NewSourceUnkLikeIdVectorFromBuilderResult(values []PUnkLikeId) SourceUnkLikeIdVector {
    return newSourceUnknownIdentifiersVectorResult(values)
}
func NewSourceUnkLikeIdVectorFromMapped(values []PUnkLikeId) SourceUnkLikeIdVector {
    return newSourceUnknownIdentifiersVectorResult(values)
}
func SourceUnkLikeIdVectorElements(v any) ([]PUnkLikeId,bool) {
    vector,ok:=v.(SourceUnkLikeIdVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func NewSourceIdnUnkVectorFromBuilderResult(values []*PIdnUnk) SourceIdnUnkVector {
    return newSourceUnknownIdentifiersVectorResult(values)
}
func NewSourceIdnUnkVectorFromMapped(values []*PIdnUnk) SourceIdnUnkVector {
    return newSourceUnknownIdentifiersVectorResult(values)
}
func SourceIdnUnkVectorElements(v any) ([]*PIdnUnk,bool) {
    vector,ok:=v.(SourceIdnUnkVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
