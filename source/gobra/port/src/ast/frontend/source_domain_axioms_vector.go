// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala1368, ParseTreeTranslator.scala544–553. The one
// partitionMap visits clauses in source order and builds two distinct
// unpositioned result Vectors, sharing Vector0 only for empty results.
// Scala 2.13.18 Vector.scala, Kiama RewriterCore.scala676–695.
package frontend

type SourceDomainAxiomsVector struct {
    cell *sourceAstVectorCell
}

type sourceDomainAxiomsVectorRepresentationUnavailable struct{}
func (*sourceDomainAxiomsVectorRepresentationUnavailable) Error() string {
    return "unresolved domain axioms source Vector representation"
}
func (v SourceDomainAxiomsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceDomainAxiomsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual partitionMap result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceDomainAxiomsVectorResult(values []*PDomainAxiom) SourceDomainAxiomsVector {
    if len(values)==0 { return SourceDomainAxiomsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceDomainAxiomsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceDomainAxiomsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceDomainAxiomsVectorFromMapped(values []*PDomainAxiom) SourceDomainAxiomsVector {
    return newSourceDomainAxiomsVectorResult(values)
}
func NewSourceDomainAxiomsVectorFromBuilderResult(values []*PDomainAxiom) SourceDomainAxiomsVector {
    return newSourceDomainAxiomsVectorResult(values)
}
func (v SourceDomainAxiomsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceDomainAxiomsVector) Values() []*PDomainAxiom {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PDomainAxiom,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PDomainAxiom)
        if !ok { panic(&sourceDomainAxiomsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceDomainAxiomsVectorElements(v any) ([]*PDomainAxiom,bool) {
    vector,ok:=v.(SourceDomainAxiomsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func(v SourceDomainAxiomsVector)At(i int)*PDomainAxiom{
    e:=v.sourceCell().elements[i]
    if e==nil{return nil}
    value,ok:=e.(*PDomainAxiom);if !ok{panic(&sourceDomainAxiomsVectorRepresentationUnavailable{})}
    return value
}
