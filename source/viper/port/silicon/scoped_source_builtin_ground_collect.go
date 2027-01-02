// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original BuiltinDomainsContributor.computeGroundTypeInstances:
// actual module receiver, Program lazy, source Set.collect and
// InsertionOrderedSet.from actual nonordered source builder.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/silver")
func sourceBuiltinGroundCollect[A silver.GenericType](w *sourceBuiltinOrderedWitness[A],ground func()(scalachamp.Set[silver.Type],bool),tag func(silver.Type)(A,bool,bool))(*sourceBuiltinOrderedSet[A],bool){
    if !w.known()||ground==nil||tag==nil||!w.module(){return nil,false}
    // Actual InsertionOrderedSet receiver before complete original
    // Program.groundTypeInstances.collect, ClassTag extractor callback
    // supplied by original concrete contributor.
    src,k:=ground();if !k{return nil,false}
    collected,k:=scalachamp.SourceSetCollectActual(src,w.keys,tag);if !k{return nil,false}
    // Original apply(Iterable)→from(nonInsertionOrderedSet) builder
    // VectorMap.empty before actual source set iterator.
    b,k:=sourceBuiltinOrderedNewBuilder(w);if !k{return nil,false}
    it,k:=scalachamp.NewSourceSetIterator(collected);if !k{return nil,false}
    for{more,k:=it.HasNext();if !k{return nil,false};if !more{break};v,k:=it.Next();if !k||!b.add(v){return nil,false}}
    return b.result()
}
