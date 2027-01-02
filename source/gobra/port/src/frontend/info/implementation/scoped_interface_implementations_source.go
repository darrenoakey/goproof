// Pinned Gobra Implements.scala interfaceImplementations and Scala 2.13.18
// groupMap. The actual retained required/guaranteed demand Sets are used,
// not the ordinary native map API or a guessed name/semantic type order.
package implementation

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
)

type scopedInterfaceImplementationMap = scalachamp.Map[*st.InterfaceT,scalachamp.Set[st.Type]]

// All admitted non-singleton Type carriers are actual native pointers in
// the reviewed product domain. The closed source primitive case objects
// have singleton class identity; no inference from printed type names.
func scopedProofDemandTypeSame(a,b st.Type)(bool,bool){
    if _,ok:=describeScopedProofDemandType(a);!ok{return false,false}
    if _,ok:=describeScopedProofDemandType(b);!ok{return false,false}
    if left,ok:=st.ProofDemandSingletonTag(a);ok{
        right,ok:=st.ProofDemandSingletonTag(b)
        return ok&&left==right,true
    }
    return a==b,true
}

// Actual (localRequiredImplements ++ localGuaranteedImplements)
// .groupMap(_._2)(_._1), using one immutable Set lookup/group builder
// domain. Unsupported type products or comparisons mean unknown.
func (o *scopedLocalTypingOwner) preparedInterfaceImplementationsIn() (scopedInterfaceImplementationMap,bool) {
    var zero scopedInterfaceImplementationMap
    if o==nil||o.demands==nil{return zero,false}
    required:=o.demands.RequiredSet()
    guaranteed:=o.demands.GuaranteedSet()
    combined,_,ok:=scalachamp.Concat(required,guaranteed)
    if !ok{return zero,false}

    itfs,ok:=scalachamp.NewOps(
        func(t *st.InterfaceT)(uint32,bool){return scopedProofDemandTypeHash(t)},
        func(a,b *st.InterfaceT)(bool,bool){return scopedProofDemandTypeEqual(a,b)},
        func(a,b *st.InterfaceT)(bool,bool){
            if _,ok:=describeScopedProofDemandType(a);!ok{return false,false}
            if _,ok:=describeScopedProofDemandType(b);!ok{return false,false}
            return a==b,true
        })
    if !ok{return zero,false}
    types,ok:=scalachamp.NewOps(scopedProofDemandTypeHash,scopedProofDemandTypeEqual,scopedProofDemandTypeSame)
    if !ok{return zero,false}
    // Each distinct key has its unique source builder result. Do not
    // pretend a native Set value's backing fields establish Scala Set
    // reference identity if an unexpected duplicate update asks for it.
    maps,ok:=scalachamp.NewMapOps(itfs,func(scalachamp.Set[st.Type],scalachamp.Set[st.Type])(bool,bool){return false,false})
    if !ok{return zero,false}
    return scalachamp.GroupMapSet(combined,maps,types,
        func(d *scopedProofDemandTuple)(*st.InterfaceT,bool){
            if !admitScopedProofDemandTuple(d){return nil,false}
            return d.demand.itf,true
        },
        func(d *scopedProofDemandTuple)(st.Type,bool){
            if !admitScopedProofDemandTuple(d){return nil,false}
            return d.demand.sub,true
        })
}

// Actual scoped TypeInfo projection for a future source Desugar consumer.
// Do not publish through the ordinary InterfaceImplementations Go map
// (which would lose the source order). The supplied scope belongs to the
// request even though this original immutable collection query is pure.
func (t *TypeInfoImpl) ScopedInterfaceImplementationsIn(s *sourcebase.AttributeScope) (scopedInterfaceImplementationMap,bool) {
    if t==nil||s==nil{return scopedInterfaceImplementationMap{},false}
    return t.requireScopedOwner().preparedInterfaceImplementationsIn()
}
