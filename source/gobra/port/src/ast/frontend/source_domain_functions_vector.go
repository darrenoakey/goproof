// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala1368, ParseTreeTranslator.scala544–553. The one
// partitionMap visits clauses in source order and builds two distinct
// unpositioned result Vectors, sharing Vector0 only for empty results.
// Scala 2.13.18 Vector.scala, Kiama RewriterCore.scala676–695.
package frontend

type SourceDomainFunctionsVector struct {
    cell *sourceAstVectorCell
}

type sourceDomainFunctionsVectorRepresentationUnavailable struct{}
func (*sourceDomainFunctionsVectorRepresentationUnavailable) Error() string {
    return "unresolved domain functions source Vector representation"
}
func (v SourceDomainFunctionsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceDomainFunctionsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual partitionMap result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceDomainFunctionsVectorResult(values []*PDomainFunction) SourceDomainFunctionsVector {
    if len(values)==0 { return SourceDomainFunctionsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceDomainFunctionsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceDomainFunctionsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceDomainFunctionsVectorFromMapped(values []*PDomainFunction) SourceDomainFunctionsVector {
    return newSourceDomainFunctionsVectorResult(values)
}
func NewSourceDomainFunctionsVectorFromBuilderResult(values []*PDomainFunction) SourceDomainFunctionsVector {
    return newSourceDomainFunctionsVectorResult(values)
}
func (v SourceDomainFunctionsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceDomainFunctionsVector) Values() []*PDomainFunction {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PDomainFunction,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PDomainFunction)
        if !ok { panic(&sourceDomainFunctionsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceDomainFunctionsVectorElements(v any) ([]*PDomainFunction,bool) {
    vector,ok:=v.(SourceDomainFunctionsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

func(v SourceDomainFunctionsVector)At(i int)*PDomainFunction{
    e:=v.sourceCell().elements[i]
    if e==nil{return nil}
    value,ok:=e.(*PDomainFunction);if !ok{panic(&sourceDomainFunctionsVectorRepresentationUnavailable{})}
    return value
}
