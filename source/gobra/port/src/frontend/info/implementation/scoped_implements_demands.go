// Value-set storage corresponding to Implements.scala's _requiredImplements
// and _guaranteedImplements. The actual source immutable Set result is
// retained, including original key representatives, factory and hash order.
package implementation

import (
    "sync"

    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
)

type scopedImplementationDemand struct {
    sub st.Type
    itf *st.InterfaceT
}
type scopedImplementationDemands struct {
    mu sync.Mutex
    required scalachamp.Set[*scopedProofDemandTuple]
    guaranteed scalachamp.Set[*scopedProofDemandTuple]
}

func newScopedImplementationDemands() *scopedImplementationDemands {
    required,ok:=scalachamp.Empty(scopedProofDemandOps,scalachamp.SetFactory)
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"required implementation demands empty"})}
    guaranteed,ok:=scalachamp.Empty(scopedProofDemandOps,scalachamp.SetFactory)
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"guaranteed implementation demands empty"})}
    return &scopedImplementationDemands{required:required,guaranteed:guaranteed}
}

func (d *scopedImplementationDemands) addIn(_ *sourcebase.AttributeScope,set *scalachamp.Set[*scopedProofDemandTuple],sub st.Type,itf *st.InterfaceT) {
    // Exact source ++= Set((sub,itf)): prepare a fresh boxed tuple and
    // generic singleton Set, then apply the actual factory-sensitive concat.
    tuple:=&scopedProofDemandTuple{demand:scopedImplementationDemand{sub:sub,itf:itf}}
    if !admitScopedProofDemandTuple(tuple){panic(scopedReceiverCollectionUnavailable{stage:"implementation demand product"})}
    one,ok:=scalachamp.Empty(scopedProofDemandOps,scalachamp.SetFactory)
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"implementation demand singleton"})}
    one,ok=one.Add(tuple)
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"implementation demand singleton"})}
    // All admitted hash/equality callbacks are pure constructor products;
    // no scoped attribution or foreign owner evaluation runs under this
    // metadata lock. Publish only after a successful complete concat.
    d.mu.Lock()
    defer d.mu.Unlock()
    next,_,ok:=scalachamp.Concat(*set,one)
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"implementation demand concat"})}
    *set=next
}
func (d *scopedImplementationDemands) RequireIn(s *sourcebase.AttributeScope,sub st.Type,itf *st.InterfaceT) {
    d.addIn(s,&d.required,sub,itf)
}
func (d *scopedImplementationDemands) GuaranteeIn(s *sourcebase.AttributeScope,sub st.Type,itf *st.InterfaceT) {
    d.addIn(s,&d.guaranteed,sub,itf)
}

// The two original external getters each read only their own immutable
// source Set. Finish's first transitive traversal must complete all required
// getters before it starts any guaranteed getters.
func (d *scopedImplementationDemands) RequiredSet() scalachamp.Set[*scopedProofDemandTuple] {
    d.mu.Lock()
    defer d.mu.Unlock()
    return d.required
}
func (d *scopedImplementationDemands) GuaranteedSet() scalachamp.Set[*scopedProofDemandTuple] {
    d.mu.Lock()
    defer d.mu.Unlock()
    return d.guaranteed
}

// Preserve the actual immutable snapshots for iteration-only consumers.
func (d *scopedImplementationDemands) SnapshotSets() (scalachamp.Set[*scopedProofDemandTuple],scalachamp.Set[*scopedProofDemandTuple]) {
    d.mu.Lock()
    defer d.mu.Unlock()
    return d.required,d.guaranteed
}

// Existing iteration-only consumers can still obtain the true ordered
// original demand values. The source collection identities remain in
// SnapshotSets for later factory-sensitive proof collection consumers.
func (d *scopedImplementationDemands) Snapshot() (required,guaranteed []scopedImplementationDemand) {
    r,g:=d.SnapshotSets()
    if !r.Each(func(t *scopedProofDemandTuple)bool{
        required=append(required,t.demand);return true
    })||!g.Each(func(t *scopedProofDemandTuple)bool{
        guaranteed=append(guaranteed,t.demand);return true
    }){panic(scopedReceiverCollectionUnavailable{stage:"implementation demand snapshot"})}
    return required,guaranteed
}
