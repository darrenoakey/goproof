// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Gobra Ast.scala329 and ParseTreeTranslator.scala
// 678–703, 1998–2009, 2050–2057, 2189–2192; Scala 2.13.18 Vector.scala
// 134–187. PBlock, PSeq, PCritical and PMatchStmtCase retain their actual
// statement-list Vector, or in declaration PSeq the covariant declaration Vector.
package frontend

type SourceStatementVector struct {
    cell *sourceAstVectorCell
}

type sourceStatementVectorRepresentationUnavailable struct{}
func (*sourceStatementVectorRepresentationUnavailable) Error() string {
    return "unresolved statement source Vector representation"
}
func (v SourceStatementVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceStatementVectorRepresentationUnavailable{}) }
    return v.cell
}
func NewSourceStatementVectorFromBuilderResult(values []PStatement) SourceStatementVector {
    if len(values)==0 { return SourceStatementVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceStatementVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceStatementVector{cell:&sourceAstVectorCell{elements:elements}}
}
func (v SourceStatementVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceStatementVector) At(i int) PStatement {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(PStatement)
    if !ok { panic(&sourceStatementVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceStatementVector) Values() []PStatement {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    result:=make([]PStatement,len(elements))
    for i:=range elements { result[i]=v.At(i) }
    return result
}
// Vector.filterNot delegates to filterImpl with flipped predicate.
// Vector0 and fully accepted Vector1 retain their collection; the BigVector
// path returns the builder result even if every element is accepted.
func (v SourceStatementVector) FilterNot(pred func(PStatement) bool) SourceStatementVector {
    values:=v.Values()
    accepted:=make([]PStatement,0,len(values))
    for _,value:=range values { if !pred(value) { accepted=append(accepted,value) } }
    if len(values)<=32 && len(accepted)==len(values) { return v }
    return NewSourceStatementVectorFromBuilderResult(accepted)
}
func SourceStatementVectorElements(v any) ([]PStatement,bool) {
    vector,ok:=v.(SourceStatementVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
func (SourceStatementVector) SourceAstVectorPositionKey() {}
