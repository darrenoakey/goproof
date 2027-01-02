// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala1071–1075, ParseTreeTranslator.scala596–599,
// Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// The mapped match-expression clause Vector is not itself positioned.
// Derived eager case/default collections remain outside the Product.
package frontend

type SourceMatchExpClausesVector struct {
    cell *sourceAstVectorCell
}

type sourceMatchExpClausesVectorRepresentationUnavailable struct{}
func (*sourceMatchExpClausesVectorRepresentationUnavailable) Error() string {
    return "unresolved match-expression clauses source Vector representation"
}
func (v SourceMatchExpClausesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceMatchExpClausesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual asScala.toVector.map result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceMatchExpClausesVectorResult(values []PMatchExpClause) SourceMatchExpClausesVector {
    if len(values)==0 { return SourceMatchExpClausesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceMatchExpClausesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceMatchExpClausesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceMatchExpClausesVectorFromMapped(values []PMatchExpClause) SourceMatchExpClausesVector {
    return newSourceMatchExpClausesVectorResult(values)
}
func NewSourceMatchExpClausesVectorFromBuilderResult(values []PMatchExpClause) SourceMatchExpClausesVector {
    return newSourceMatchExpClausesVectorResult(values)
}
func (v SourceMatchExpClausesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceMatchExpClausesVector) Values() []PMatchExpClause {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PMatchExpClause,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PMatchExpClause)
        if !ok { panic(&sourceMatchExpClausesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceMatchExpClausesVectorElements(v any) ([]PMatchExpClause,bool) {
    vector,ok:=v.(SourceMatchExpClausesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
