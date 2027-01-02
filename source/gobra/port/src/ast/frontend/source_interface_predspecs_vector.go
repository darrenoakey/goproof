// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala787–789, ParseTreeTranslator.scala419–429.
// Method/predicate visitListNode results are range-positioned; the
// mapped embedded-name result is unpositioned. Scala Vector.filter
// and partition retain or create cells according to their source laws.
package frontend

type SourceInterfacePredSpecsVector struct {
    cell *sourceAstVectorCell
}

type sourceInterfacePredSpecsVectorRepresentationUnavailable struct{}
func (*sourceInterfacePredSpecsVectorRepresentationUnavailable) Error() string {
    return "unresolved interface predicate specifications source Vector representation"
}
func (v SourceInterfacePredSpecsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceInterfacePredSpecsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual map/visitListNode/partition result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceInterfacePredSpecsVectorResult(values []*PMPredicateSig) SourceInterfacePredSpecsVector {
    if len(values)==0 { return SourceInterfacePredSpecsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceInterfacePredSpecsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceInterfacePredSpecsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceInterfacePredSpecsVectorFromMapped(values []*PMPredicateSig) SourceInterfacePredSpecsVector {
    return newSourceInterfacePredSpecsVectorResult(values)
}
func NewSourceInterfacePredSpecsVectorFromBuilderResult(values []*PMPredicateSig) SourceInterfacePredSpecsVector {
    return newSourceInterfacePredSpecsVectorResult(values)
}
func (v SourceInterfacePredSpecsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceInterfacePredSpecsVector) Values() []*PMPredicateSig {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PMPredicateSig,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PMPredicateSig)
        if !ok { panic(&sourceInterfacePredSpecsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceInterfacePredSpecsVectorElements(v any) ([]*PMPredicateSig,bool) {
    vector,ok:=v.(SourceInterfacePredSpecsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

// Vector.filter returns the original Vector0 or fully accepted Vector1;
// changed and BigVector results come from the source builder.
func (v SourceInterfacePredSpecsVector) Filter(pred func(*PMPredicateSig) bool) SourceInterfacePredSpecsVector {
    values:=v.Values()
    accepted:=make([]*PMPredicateSig,0,len(values))
    for _,value:=range values { if pred(value) { accepted=append(accepted,value) } }
    if len(values)<=32 && len(accepted)==len(values) { return v }
    return NewSourceInterfacePredSpecsVectorFromBuilderResult(accepted)
}
// StrictOptimizedIterableOps.partition uses a single pass and two builders.
func (v SourceInterfacePredSpecsVector) Partition(pred func(*PMPredicateSig) bool) (SourceInterfacePredSpecsVector,SourceInterfacePredSpecsVector) {
    var left,right []*PMPredicateSig
    for _,value:=range v.Values() { if pred(value) { left=append(left,value) } else { right=append(right,value) } }
    return NewSourceInterfacePredSpecsVectorFromBuilderResult(left),NewSourceInterfacePredSpecsVectorFromBuilderResult(right)
}
