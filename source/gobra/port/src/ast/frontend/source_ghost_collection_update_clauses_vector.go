// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala1222–1232, ParseTreeTranslator.scala1341–1343,
// 1486–1494 and Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// Updates wraps the unpositioned mapped Vector, retained without copying
// by PGhostCollectionUpdate. Each mapped clause is positioned, while the
// synthetic single-clause constructor builds an unpositioned singleton.
package frontend

type SourceGhostCollectionUpdateClausesVector struct {
    cell *sourceAstVectorCell
}

type sourceGhostCollectionUpdateClausesVectorRepresentationUnavailable struct{}
func (*sourceGhostCollectionUpdateClausesVectorRepresentationUnavailable) Error() string {
    return "unresolved ghost collection update clauses source Vector representation"
}
func (v SourceGhostCollectionUpdateClausesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceGhostCollectionUpdateClausesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual Updates mapped clauses, synthetic singleton and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceGhostCollectionUpdateClausesVectorResult(values []*PGhostCollectionUpdateClause) SourceGhostCollectionUpdateClausesVector {
    if len(values)==0 { return SourceGhostCollectionUpdateClausesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceGhostCollectionUpdateClausesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceGhostCollectionUpdateClausesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceGhostCollectionUpdateClausesVectorFromMapped(values []*PGhostCollectionUpdateClause) SourceGhostCollectionUpdateClausesVector {
    return newSourceGhostCollectionUpdateClausesVectorResult(values)
}
func NewSourceGhostCollectionUpdateClausesVectorFromBuilderResult(values []*PGhostCollectionUpdateClause) SourceGhostCollectionUpdateClausesVector {
    return newSourceGhostCollectionUpdateClausesVectorResult(values)
}
func (v SourceGhostCollectionUpdateClausesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceGhostCollectionUpdateClausesVector) At(i int) *PGhostCollectionUpdateClause {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PGhostCollectionUpdateClause)
    if !ok { panic(&sourceGhostCollectionUpdateClausesVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceGhostCollectionUpdateClausesVector) Values() []*PGhostCollectionUpdateClause {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PGhostCollectionUpdateClause,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PGhostCollectionUpdateClause)
        if !ok { panic(&sourceGhostCollectionUpdateClausesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceGhostCollectionUpdateClausesVectorElements(v any) ([]*PGhostCollectionUpdateClause,bool) {
    vector,ok:=v.(SourceGhostCollectionUpdateClausesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourceGhostCollectionUpdateClausesVector) SourceAstVectorPositionKey() {}
