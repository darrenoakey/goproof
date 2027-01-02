// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.getFTVDepths selected map.map of signed depths.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceDomainDepthMapTransform(m sourceDomainLuggageMap,ops *scalachamp.MapOps[*TypeVar,int32],f func(*TypeVar,int32)(int32,bool))(sourceDomainLuggageMap,bool){
    var no sourceDomainLuggageMap
    if !m.Valid()||ops==nil||f==nil{return no,false}
    // Original compact MapOps.map creates View.Map, then actual mapFactory.from.
    // Small Map.from calls View.Map.isEmpty, delegated to underlying
    // Map.isEmpty; concrete HashMap instead overrides map via collection
    // StrictOptimizedMapOps.strictOptimizedMap(mapFactory.newBuilder,f).
    if m.Factory()==scalachamp.SmallMapFactory&&m.Len()==0{return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)}
    builder,k:=scalachamp.NewMapBuilder(ops,m.Factory());if !k{return no,false}
    // Compact Growable.addAll opens View.Map.iterator; hashed strict
    // map opens receiver.iterator after builder, and each next
    // obtains original fresh source Tuple2 before callback and fresh
    // result tuple before builder.addOne.
    it,k:=scalachamp.NewSourceMapPairIterator(m);if !k{return no,false}
    for{more,k:=it.HasNext();if !k{return no,false};if !more{break};p,k:=it.Next();if !k||p==nil{return no,false};depth,k:=f(p.Key,p.Value);if !k{return no,false};pair:=&sourceDomainLuggagePair{p.Key,depth};if !builder.Add(pair.key,pair.depth){return no,false}}
    return builder.Result(),true
}
func sourceDomainDepthIncrement(m sourceDomainLuggageMap,ops *scalachamp.MapOps[*TypeVar,int32])(sourceDomainLuggageMap,bool){
    return sourceDomainDepthMapTransform(m,ops,func(_ *TypeVar,d int32)(int32,bool){return d+1,true})
}
