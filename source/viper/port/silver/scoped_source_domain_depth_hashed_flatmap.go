// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances selected strict HashMap.flatMap.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceDomainDepthHashedMapFlatMap(m scalachamp.Map[*TypeVar,Type],ops *scalachamp.MapOps[*TypeVar,int32],f func(Type)(sourceDomainLuggageMap,bool))(sourceDomainLuggageMap,bool){
    var no sourceDomainLuggageMap
    if !m.Valid()||m.Factory()!=scalachamp.HashMapFactory||ops==nil||f==nil{return no,false}
    // Actual HashMap StrictOptimizedMapOps.flatMap constructs its own
    // HashMap builder before outer iterator and independent complete
    // per-binding callback; each inner actual Map.addAll finishes
    // before next outer binding. No View.FlatMap or isEmpty probe.
    builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.HashMapFactory);if !k{return no,false}
    outer,k:=scalachamp.NewSourceMapPairIterator(m);if !k{return no,false}
    for{
        more,k:=outer.HasNext();if !k{return no,false};if !more{break}
        p,k:=outer.Next();if !k||p==nil||!sourceDomainTypeKeyKnown(p.Key){return no,false}
        inner,k:=f(p.Value);if !k||!builder.AddHashBuilderSourceMap(inner){return no,false}
    }
    return builder.Result(),true
}
