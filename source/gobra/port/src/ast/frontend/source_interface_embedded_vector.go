// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala787–789, ParseTreeTranslator.scala419–429.
// Method/predicate visitListNode results are range-positioned; the
// mapped embedded-name result is unpositioned. Scala Vector.filter
// and partition retain or create cells according to their source laws.
package frontend

type SourceInterfaceEmbeddedVector struct {
    cell *sourceAstVectorCell
}

type sourceInterfaceEmbeddedVectorRepresentationUnavailable struct{}
func (*sourceInterfaceEmbeddedVectorRepresentationUnavailable) Error() string {
    return "unresolved interface embedded names source Vector representation"
}
func (v SourceInterfaceEmbeddedVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceInterfaceEmbeddedVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual map/visitListNode/partition result and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceInterfaceEmbeddedVectorResult(values []*PInterfaceName) SourceInterfaceEmbeddedVector {
    if len(values)==0 { return SourceInterfaceEmbeddedVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceInterfaceEmbeddedVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceInterfaceEmbeddedVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceInterfaceEmbeddedVectorFromMapped(values []*PInterfaceName) SourceInterfaceEmbeddedVector {
    return newSourceInterfaceEmbeddedVectorResult(values)
}
func NewSourceInterfaceEmbeddedVectorFromBuilderResult(values []*PInterfaceName) SourceInterfaceEmbeddedVector {
    return newSourceInterfaceEmbeddedVectorResult(values)
}
func (v SourceInterfaceEmbeddedVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceInterfaceEmbeddedVector) Values() []*PInterfaceName {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PInterfaceName,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PInterfaceName)
        if !ok { panic(&sourceInterfaceEmbeddedVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceInterfaceEmbeddedVectorElements(v any) ([]*PInterfaceName,bool) {
    vector,ok:=v.(SourceInterfaceEmbeddedVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

// Vector.filter returns the original Vector0 or fully accepted Vector1;
// changed and BigVector results come from the source builder.
func (v SourceInterfaceEmbeddedVector) Filter(pred func(*PInterfaceName) bool) SourceInterfaceEmbeddedVector {
    values:=v.Values()
    accepted:=make([]*PInterfaceName,0,len(values))
    for _,value:=range values { if pred(value) { accepted=append(accepted,value) } }
    if len(values)<=32 && len(accepted)==len(values) { return v }
    return NewSourceInterfaceEmbeddedVectorFromBuilderResult(accepted)
}
// StrictOptimizedIterableOps.partition uses a single pass and two builders.
func (v SourceInterfaceEmbeddedVector) Partition(pred func(*PInterfaceName) bool) (SourceInterfaceEmbeddedVector,SourceInterfaceEmbeddedVector) {
    var left,right []*PInterfaceName
    for _,value:=range v.Values() { if pred(value) { left=append(left,value) } else { right=append(right,value) } }
    return NewSourceInterfaceEmbeddedVectorFromBuilderResult(left),NewSourceInterfaceEmbeddedVectorFromBuilderResult(right)
}
