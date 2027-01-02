// Pinned Gobra GhostMemberTyping.scala: localImplementationProofs,
// providedImplProofs and groupedProofs collect. Actual source Tuple4 and
// Tuple2 products in the admitted Type / Vector[String] domain.
package implementation

import (
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

func proofStringVectorAdmitted(values []string)bool{
    for _,v:=range values{if _,ok:=util.ScalaUTF16StringHash(v);!ok{return false}}
    return true
}
func proofStringVectorHash(values []string)(uint32,bool){
    hashes:=make([]uint32,0,len(values))
    for _,v:=range values{h,ok:=util.ScalaUTF16StringHash(v);if !ok{return 0,false};hashes=append(hashes,h)}
    return util.ScalaVectorValueHash(hashes),true
}
func proofStringVectorEqual(left,right []string)bool{
    if len(left)!=len(right){return false}
    for i,v:=range left{if v!=right[i]{return false}}
    return true
}

// The local lazy vector retains the actual distinct boxed source Tuple4
// allocations, including duplicates. Reference identity is never inferred
// from equal constructor values or the native backing slice.
func admitScopedLocalProof(p *scopedLocalImplProof)bool{
    if p==nil||p.itf==nil{return false}
    _,sub:=describeScopedProofDemandType(p.sub)
    _,itf:=describeScopedProofDemandType(p.itf)
    return sub&&itf&&proofStringVectorAdmitted(p.alias)&&proofStringVectorAdmitted(p.methods)
}
func scopedLocalProofHash(p *scopedLocalImplProof)(uint32,bool){
    if !admitScopedLocalProof(p){return 0,false}
    sub,ok:=scopedProofDemandTypeHash(p.sub);if !ok{return 0,false}
    itf,ok:=scopedProofDemandTypeHash(p.itf);if !ok{return 0,false}
    alias,ok:=proofStringVectorHash(p.alias);if !ok{return 0,false}
    methods,ok:=proofStringVectorHash(p.methods);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Tuple4",sub,itf,alias,methods)
}
func scopedLocalProofEqual(a,b *scopedLocalImplProof)(bool,bool){
    if !admitScopedLocalProof(a)||!admitScopedLocalProof(b){return false,false}
    if a==b{return true,true}
    eq,ok:=scopedProofDemandTypeEqual(a.sub,b.sub);if !ok||!eq{return eq,ok}
    eq,ok=scopedProofDemandTypeEqual(a.itf,b.itf);if !ok||!eq{return eq,ok}
    return proofStringVectorEqual(a.alias,b.alias)&&proofStringVectorEqual(a.methods,b.methods),true
}

func scopedPreparedProvidedProofsIn(s *sourcebase.AttributeScope,owners scalachamp.Set[*TypeInfoImpl],generation *info.ScopedTypeInfoGenerationID) (scalachamp.Set[*scopedLocalImplProof],bool) {
    var zero scalachamp.Set[*scopedLocalImplProof]
    if !owners.Valid()||generation==nil{return zero,false}
    ops,ok:=scalachamp.NewOps(scopedLocalProofHash,scopedLocalProofEqual,
        func(a,b *scopedLocalImplProof)(bool,bool){
            if !admitScopedLocalProof(a)||!admitScopedLocalProof(b){return false,false}
            return a==b,true
        })
    if !ok{return zero,false}
    return scalachamp.FlatMap(owners,ops,func(t *TypeInfoImpl)(scalachamp.Batch[*scopedLocalImplProof],bool){
        if t==nil||!t.ScopedTypeInfoReadyFor(generation,nil){return scalachamp.Batch[*scopedLocalImplProof]{},false}
        local:=t.requireScopedOwner().localImplementationProofs
        if local==nil{return scalachamp.Batch[*scopedLocalImplProof]{},false}
        // Source each local lazy vector is forced once in the actual
        // owners Set's traversal order using the caller's same scope.
        proofs:=local.ValueIn(s)
        for _,p:=range proofs{if !admitScopedLocalProof(p){return scalachamp.Batch[*scopedLocalImplProof]{},false}}
        return scalachamp.Values(proofs),true
    })
}

// groupedProofs collects the selected provided proofs as fresh Tuple2
// (aliasVector,methodsVector), not a slice of the original Tuple4s.
// Distinct provided tuples may select equal bodies; retain actual Set
// collect factory and equality so source multiplicity does not inflate.
type scopedFinishProofBody struct{ alias,methods []string }
func admitScopedFinishProofBody(x *scopedFinishProofBody)bool{
    return x!=nil&&proofStringVectorAdmitted(x.alias)&&proofStringVectorAdmitted(x.methods)
}
func scopedFinishProofBodyHash(x *scopedFinishProofBody)(uint32,bool){
    if !admitScopedFinishProofBody(x){return 0,false}
    a,ok:=proofStringVectorHash(x.alias);if !ok{return 0,false}
    m,ok:=proofStringVectorHash(x.methods);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Tuple2",a,m)
}
func scopedFinishProofBodyEqual(a,b *scopedFinishProofBody)(bool,bool){
    if !admitScopedFinishProofBody(a)||!admitScopedFinishProofBody(b){return false,false}
    if a==b{return true,true}
    return proofStringVectorEqual(a.alias,b.alias)&&proofStringVectorEqual(a.methods,b.methods),true
}
func scopedPreparedProvidedProofBodies(provided scalachamp.Set[*scopedLocalImplProof],demand *scopedProofDemandTuple) (scalachamp.Set[*scopedFinishProofBody],bool){
    var zero scalachamp.Set[*scopedFinishProofBody]
    if !provided.Valid()||!admitScopedProofDemandTuple(demand){return zero,false}
    ops,ok:=scalachamp.NewOps(scopedFinishProofBodyHash,scopedFinishProofBodyEqual,
        func(a,b *scopedFinishProofBody)(bool,bool){
            if !admitScopedFinishProofBody(a)||!admitScopedFinishProofBody(b){return false,false}
            return a==b,true
        })
    if !ok{return zero,false}
    result,ok:=scalachamp.NewBuilder(ops,provided.Factory())
    if !ok{return zero,false}
    if !provided.Each(func(p *scopedLocalImplProof)bool{
        if !admitScopedLocalProof(p){return false}
        eq,known:=scopedProofDemandTypeEqual(demand.demand.sub,p.sub)
        if !known{return false}
        if !eq{return true}
        eq,known=scopedProofDemandTypeEqual(demand.demand.itf,p.itf)
        if !known{return false}
        if !eq{return true}
        return result.Add(&scopedFinishProofBody{alias:p.alias,methods:p.methods})
    }){return zero,false}
    return result.Result(),true
}
