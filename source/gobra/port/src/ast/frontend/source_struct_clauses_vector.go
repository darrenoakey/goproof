// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala743–755, ParseTreeTranslator.scala302–320,
// GhostLessPrinter.scala194–195,207–208, GoifyingPrinter.scala278–282,303–304.
// The mapped struct clauses are unpositioned. Scala Vector.filter and
// strict partition retain or create cells according to their source laws.
// Derived embedded lazy value and fields method remain separate ABI.
package frontend

type SourceStructClausesVector struct {
    cell *sourceAstVectorCell
}

type sourceStructClausesVectorRepresentationUnavailable struct{}
func (*sourceStructClausesVectorRepresentationUnavailable) Error() string {
    return "unresolved struct clauses source Vector representation"
}
func (v SourceStructClausesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceStructClausesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual map/partition result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceStructClausesVectorResult(values []PStructClause) SourceStructClausesVector {
    if len(values)==0 { return SourceStructClausesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceStructClausesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceStructClausesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceStructClausesVectorFromMapped(values []PStructClause) SourceStructClausesVector {
    return newSourceStructClausesVectorResult(values)
}
func NewSourceStructClausesVectorFromBuilderResult(values []PStructClause) SourceStructClausesVector {
    return newSourceStructClausesVectorResult(values)
}
func (v SourceStructClausesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceStructClausesVector) Values() []PStructClause {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PStructClause,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PStructClause)
        if !ok { panic(&sourceStructClausesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceStructClausesVectorElements(v any) ([]PStructClause,bool) {
    vector,ok:=v.(SourceStructClausesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

// Vector.filter returns the original Vector0 or fully accepted Vector1;
// changed and BigVector results come from the source builder.
func (v SourceStructClausesVector) Filter(pred func(PStructClause) bool) SourceStructClausesVector {
    values:=v.Values()
    accepted:=make([]PStructClause,0,len(values))
    for _,value:=range values { if pred(value) { accepted=append(accepted,value) } }
    if len(values)<=32 && len(accepted)==len(values) { return v }
    return NewSourceStructClausesVectorFromBuilderResult(accepted)
}
// StrictOptimizedIterableOps.partition uses a single pass and two builders.
func (v SourceStructClausesVector) Partition(pred func(PStructClause) bool) (SourceStructClausesVector,SourceStructClausesVector) {
    var left,right []PStructClause
    for _,value:=range v.Values() { if pred(value) { left=append(left,value) } else { right=append(right,value) } }
    return NewSourceStructClausesVectorFromBuilderResult(left),NewSourceStructClausesVectorFromBuilderResult(right)
}

func (SourceStructClausesVector) SourceAstVectorPositionKey() {}
