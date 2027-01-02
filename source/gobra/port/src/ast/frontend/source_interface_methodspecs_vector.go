// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala787–789, ParseTreeTranslator.scala419–429.
// Method/predicate visitListNode results are range-positioned; the
// mapped embedded-name result is unpositioned. Scala Vector.filter
// and partition retain or create cells according to their source laws.
package frontend

type SourceInterfaceMethodSpecsVector struct {
    cell *sourceAstVectorCell
}

type sourceInterfaceMethodSpecsVectorRepresentationUnavailable struct{}
func (*sourceInterfaceMethodSpecsVectorRepresentationUnavailable) Error() string {
    return "unresolved interface method specifications source Vector representation"
}
func (v SourceInterfaceMethodSpecsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceInterfaceMethodSpecsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual map/visitListNode/partition result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceInterfaceMethodSpecsVectorResult(values []*PMethodSig) SourceInterfaceMethodSpecsVector {
    if len(values)==0 { return SourceInterfaceMethodSpecsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceInterfaceMethodSpecsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceInterfaceMethodSpecsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceInterfaceMethodSpecsVectorFromMapped(values []*PMethodSig) SourceInterfaceMethodSpecsVector {
    return newSourceInterfaceMethodSpecsVectorResult(values)
}
func NewSourceInterfaceMethodSpecsVectorFromBuilderResult(values []*PMethodSig) SourceInterfaceMethodSpecsVector {
    return newSourceInterfaceMethodSpecsVectorResult(values)
}
func (v SourceInterfaceMethodSpecsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceInterfaceMethodSpecsVector) Values() []*PMethodSig {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PMethodSig,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PMethodSig)
        if !ok { panic(&sourceInterfaceMethodSpecsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceInterfaceMethodSpecsVectorElements(v any) ([]*PMethodSig,bool) {
    vector,ok:=v.(SourceInterfaceMethodSpecsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

// Vector.filter returns the original Vector0 or fully accepted Vector1;
// changed and BigVector results come from the source builder.
func (v SourceInterfaceMethodSpecsVector) Filter(pred func(*PMethodSig) bool) SourceInterfaceMethodSpecsVector {
    values:=v.Values()
    accepted:=make([]*PMethodSig,0,len(values))
    for _,value:=range values { if pred(value) { accepted=append(accepted,value) } }
    if len(values)<=32 && len(accepted)==len(values) { return v }
    return NewSourceInterfaceMethodSpecsVectorFromBuilderResult(accepted)
}
// StrictOptimizedIterableOps.partition uses a single pass and two builders.
func (v SourceInterfaceMethodSpecsVector) Partition(pred func(*PMethodSig) bool) (SourceInterfaceMethodSpecsVector,SourceInterfaceMethodSpecsVector) {
    var left,right []*PMethodSig
    for _,value:=range v.Values() { if pred(value) { left=append(left,value) } else { right=append(right,value) } }
    return NewSourceInterfaceMethodSpecsVectorFromBuilderResult(left),NewSourceInterfaceMethodSpecsVectorFromBuilderResult(right)
}
