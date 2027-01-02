// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultSetsContributor override selected no-QP path.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/silver")
func sourceBuiltinComputeSetGround(x BuiltinDomainsContributor,p *silver.Program,w *sourceBuiltinAnalyzeEffects)(*sourceBuiltinOrderedSet[silver.GenericType],bool){
    if !sourceBuiltinConcreteKnown(x)||!w.known(){return nil,false}
    o,_,_,_:=sourceBuiltinConcreteFields(x);if o.kind!="Set"{return nil,false}
    // Original super.computeGroundTypeInstances before existsDefined.
    result,k:=sourceBuiltinGroundCollect(w.groundTypes,func()(scalachamp.Set[silver.Type],bool){return w.ground.GroundTypeInstances(p)},func(t silver.Type)(silver.GenericType,bool,bool){return o.tag(t)});if !k{return nil,false}
    required,k:=silver.ScopedSourceBuiltinQuantifiedSetsRequired(p);if !k{return nil,false}
    if required{
        fields,k:=silver.ScopedSourceProgramFieldsOf(p);if !k{return nil,false}
        // Original Program.fields foreach, current result receiver
        // before independent field.typ and SetType, then actual incl.
        for rest:=fields.Fields;!rest.IsEmpty();rest=rest.DropOne(){
            old:=result;field:=rest.Head();typ,k:=silver.ScopedSourceBuiltinFieldType(field);if !k{return nil,false}
            set,k:=silver.ScopedSourceBuiltinSetType(typ);if !k{return nil,false}
            result,k=old.incl(set);if !k{return nil,false}
        }
        old:=result;refs,k:=silver.ScopedSourceBuiltinSetType(silver.Ref);if !k{return nil,false}
        result,k=old.incl(refs);if !k{return nil,false}
        old=result
        // Original nested ViperEmbedding companion before stable Snap,
        // then actual fresh embedding and outer source SetType.
        if w.embeddingCompanion==nil||!w.embeddingCompanion()||w.embeddingSorts==nil{return nil,false}
        snap,k:=sourceAtomicSort("Snap",w.embeddingSorts);if !k{return nil,false}
        embedding,k:=sourceNewViperEmbedding(snap);if !k{return nil,false}
        snaps,k:=silver.ScopedSourceBuiltinSetType(embedding);if !k{return nil,false}
        result,k=old.incl(snaps);if !k{return nil,false}
    }
    // Original setTypeInstances ++= independent ground collect.flatten.
    old:=result
    maps,k:=sourceBuiltinMapGroundSets(p,w);if !k{return nil,false}
    result,k=sourceBuiltinOrderedConcatGroundSets(old,maps);if !k{return nil,false}
    return result,true
}
