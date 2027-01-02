// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala1005–1010, ParseTreeTranslator.scala1032–1037,2624–2628
// and Kiama Comparison.scala26–44 and RewriterCore.scala676–695.
// The original visitListNode maps elements in order and positions its actual
// nonempty Vector from head to last. The proof retains that Vector.
package frontend

type SourceImplementationProofAliasesVector struct {
    cell *sourceAstVectorCell
}

type sourceImplementationProofAliasesVectorRepresentationUnavailable struct{}
func (*sourceImplementationProofAliasesVectorRepresentationUnavailable) Error() string {
    return "unresolved implementation proof aliases source Vector representation"
}
func (v SourceImplementationProofAliasesVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceImplementationProofAliasesVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual visitListNode mapped result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceImplementationProofAliasesVectorResult(values []*PImplementationProofPredicateAlias) SourceImplementationProofAliasesVector {
    if len(values)==0 { return SourceImplementationProofAliasesVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceImplementationProofAliasesVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceImplementationProofAliasesVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceImplementationProofAliasesVectorFromMapped(values []*PImplementationProofPredicateAlias) SourceImplementationProofAliasesVector {
    return newSourceImplementationProofAliasesVectorResult(values)
}
func NewSourceImplementationProofAliasesVectorFromBuilderResult(values []*PImplementationProofPredicateAlias) SourceImplementationProofAliasesVector {
    return newSourceImplementationProofAliasesVectorResult(values)
}
func (v SourceImplementationProofAliasesVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceImplementationProofAliasesVector) At(i int) *PImplementationProofPredicateAlias {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PImplementationProofPredicateAlias)
    if !ok { panic(&sourceImplementationProofAliasesVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceImplementationProofAliasesVector) Values() []*PImplementationProofPredicateAlias {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PImplementationProofPredicateAlias,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PImplementationProofPredicateAlias)
        if !ok { panic(&sourceImplementationProofAliasesVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceImplementationProofAliasesVectorElements(v any) ([]*PImplementationProofPredicateAlias,bool) {
    vector,ok:=v.(SourceImplementationProofAliasesVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
