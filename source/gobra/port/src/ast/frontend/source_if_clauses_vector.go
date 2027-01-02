// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala271/273, ParseTreeTranslator.scala1943–1972
// and Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// ifclauses.view.map(visitIfClause).toVector visits outer-to-inner and
// creates a collection before Else is visited. The Vector is not itself positioned;
// its clauses and final PIfStmt are positioned by the original parser.
package frontend

type SourceIfClausesVector struct {
    cell *sourceAstVectorCell
}

type sourceIfClausesVectorRepresentationUnavailable struct{}
func (*sourceIfClausesVectorRepresentationUnavailable) Error() string {
    return "unresolved if clauses source Vector representation"
}
func (v SourceIfClausesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceIfClausesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual ifclauses.view.map(visitIfClause).toVector and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceIfClausesVectorResult(values []*PIfClause) SourceIfClausesVector {
    if len(values)==0 { return SourceIfClausesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceIfClausesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceIfClausesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceIfClausesVectorFromMapped(values []*PIfClause) SourceIfClausesVector {
    return newSourceIfClausesVectorResult(values)
}
func NewSourceIfClausesVectorFromBuilderResult(values []*PIfClause) SourceIfClausesVector {
    return newSourceIfClausesVectorResult(values)
}
func (v SourceIfClausesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceIfClausesVector) At(i int) *PIfClause {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PIfClause)
    if !ok { panic(&sourceIfClausesVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceIfClausesVector) Values() []*PIfClause {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PIfClause,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PIfClause)
        if !ok { panic(&sourceIfClausesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceIfClausesVectorElements(v any) ([]*PIfClause,bool) {
    vector,ok:=v.(SourceIfClausesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
