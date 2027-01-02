// Pinned Gobra GhostMemberTyping.scala wellImplementationProofs:
// typeInfos.flatMap(_.localRequiredImplements), then
// typeInfos.flatMap(_.localGuaranteedImplements), then foundRequired diff foundGuaranteed.
// The caller supplies the one actual source transitive owner Set, including
// its factory; no Stats projection/map or reconstructed owner vector.
package implementation

import (
    "gobra-direct/frontend/info"
    "gobra-direct/viper/deps/scalachamp"
)

func scopedPreparedFinishRequiredDiff(owners scalachamp.Set[*TypeInfoImpl],generation *info.ScopedTypeInfoGenerationID) (scalachamp.Set[*scopedProofDemandTuple],bool) {
    var zero scalachamp.Set[*scopedProofDemandTuple]
    if !owners.Valid()||generation==nil{return zero,false}
    // Non-effectful exact owner/generation admission, not an extra source
    // demand getter. Unknown/unpublished owner cannot produce an empty set.
    if !owners.Each(func(t *TypeInfoImpl)bool{
        return t!=nil&&t.ScopedTypeInfoReadyFor(generation,nil)&&t.requireScopedOwner().demands!=nil
    }){return zero,false}

    required,ok:=scalachamp.FlatMap(owners,scopedProofDemandOps,
        func(t *TypeInfoImpl)(scalachamp.Batch[*scopedProofDemandTuple],bool){
            return scalachamp.FromSet(t.requireScopedOwner().demands.RequiredSet()),true
        })
    if !ok{return zero,false}
    guaranteed,ok:=scalachamp.FlatMap(owners,scopedProofDemandOps,
        func(t *TypeInfoImpl)(scalachamp.Batch[*scopedProofDemandTuple],bool){
            return scalachamp.FromSet(t.requireScopedOwner().demands.GuaranteedSet()),true
        })
    if !ok{return zero,false}
    // Preserve the actual resulting Set factory and selected tuple
    // representatives for the subsequent source toVector and flatMap.
    return required.Diff(guaranteed)
}
