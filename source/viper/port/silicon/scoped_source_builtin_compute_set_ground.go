// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultSetsContributor override selected no-QP path.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/silver")
func sourceBuiltinComputeSetGround(x BuiltinDomainsContributor,p *silver.Program,w *sourceBuiltinAnalyzeEffects)(*sourceBuiltinOrderedSet[silver.GenericType],bool){
    if !sourceBuiltinConcreteKnown(x)||!w.known(){return nil,false}
    o,_,_,_:=sourceBuiltinConcreteFields(x);if o.kind!="Set"{return nil,false}
    // Original super.computeGroundTypeInstances before existsDefined.
    result,k:=sourceBuiltinGroundCollect(w.groundTypes,func()(scalachamp.Set[silver.Type],bool){return w.ground.GroundTypeInstances(p)},func(t silver.Type)(silver.GenericType,bool,bool){return o.tag(t)});if !k{return nil,false}
    required,k:=silver.ScopedSourceBuiltinQuantifiedSetsRequired(p);if !k||required{return nil,false}
    // Positive QP path (including ViperEmbedding(Snap) source key)
    // remains held, never bypassed by the selected false branch.
    // Original setTypeInstances ++= independent ground collect.flatten.
    old:=result
    maps,k:=sourceBuiltinMapGroundSets(p,w);if !k{return nil,false}
    result,k=sourceBuiltinOrderedConcatGroundSets(old,maps);if !k{return nil,false}
    return result,true
}
