// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala1067–1069, ParseTreeTranslator.scala
// (586–593), Kiama Comparison.scala26–44
// and RewriterCore.scala676–695. Only the concrete PMatchStatement.Clauses
// mapped unpositioned Vector is represented.
package frontend

type SourceMatchStmtClausesVector struct {
    cell *sourceAstVectorCell
}

type sourceMatchStmtClausesVectorRepresentationUnavailable struct{}
func (*sourceMatchStmtClausesVectorRepresentationUnavailable) Error() string {
    return "unresolved match-statement clauses source Vector representation"
}
func (v SourceMatchStmtClausesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceMatchStmtClausesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual match statement clause map and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceMatchStmtClausesVectorResult(values []*PMatchStmtCase) SourceMatchStmtClausesVector {
    if len(values)==0 { return SourceMatchStmtClausesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceMatchStmtClausesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceMatchStmtClausesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceMatchStmtClausesVectorFromMapped(values []*PMatchStmtCase) SourceMatchStmtClausesVector {
    return newSourceMatchStmtClausesVectorResult(values)
}
func NewSourceMatchStmtClausesVectorFromBuilderResult(values []*PMatchStmtCase) SourceMatchStmtClausesVector {
    return newSourceMatchStmtClausesVectorResult(values)
}
func (v SourceMatchStmtClausesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceMatchStmtClausesVector) Values() []*PMatchStmtCase {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PMatchStmtCase,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PMatchStmtCase)
        if !ok { panic(&sourceMatchStmtClausesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceMatchStmtClausesVectorElements(v any) ([]*PMatchStmtCase,bool) {
    vector,ok:=v.(SourceMatchStmtClausesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func (SourceMatchStmtClausesVector) SourceAstVectorPositionKey() {}
