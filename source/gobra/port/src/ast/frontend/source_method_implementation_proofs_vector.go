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

type SourceMethodImplementationProofsVector struct {
    cell *sourceAstVectorCell
}

type sourceMethodImplementationProofsVectorRepresentationUnavailable struct{}
func (*sourceMethodImplementationProofsVectorRepresentationUnavailable) Error() string {
    return "unresolved method implementation proofs source Vector representation"
}
func (v SourceMethodImplementationProofsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceMethodImplementationProofsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual visitListNode mapped result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceMethodImplementationProofsVectorResult(values []*PMethodImplementationProof) SourceMethodImplementationProofsVector {
    if len(values)==0 { return SourceMethodImplementationProofsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceMethodImplementationProofsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceMethodImplementationProofsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceMethodImplementationProofsVectorFromMapped(values []*PMethodImplementationProof) SourceMethodImplementationProofsVector {
    return newSourceMethodImplementationProofsVectorResult(values)
}
func NewSourceMethodImplementationProofsVectorFromBuilderResult(values []*PMethodImplementationProof) SourceMethodImplementationProofsVector {
    return newSourceMethodImplementationProofsVectorResult(values)
}
func (v SourceMethodImplementationProofsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceMethodImplementationProofsVector) At(i int) *PMethodImplementationProof {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(*PMethodImplementationProof)
    if !ok { panic(&sourceMethodImplementationProofsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceMethodImplementationProofsVector) Values() []*PMethodImplementationProof {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PMethodImplementationProof,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PMethodImplementationProof)
        if !ok { panic(&sourceMethodImplementationProofsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceMethodImplementationProofsVectorElements(v any) ([]*PMethodImplementationProof,bool) {
    vector,ok:=v.(SourceMethodImplementationProofsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
