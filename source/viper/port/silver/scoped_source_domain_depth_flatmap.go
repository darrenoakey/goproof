// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.getFTVDepths selected compact map.flatMap.
package silver
import "gobra-direct/viper/deps/scalachamp"
type sourceDomainDepthFlatIterator struct{
    outer *scalachamp.SourceMapPairIterator[*TypeVar,Type]
    inner *scalachamp.SourceMapPairIterator[*TypeVar,int32]
    apply func(Type)(sourceDomainLuggageMap,bool)
    status int
}
func sourceDomainDepthFlatOpen(m scalachamp.Map[*TypeVar,Type],f func(Type)(sourceDomainLuggageMap,bool))(*sourceDomainDepthFlatIterator,bool){
    outer,k:=scalachamp.NewSourceMapPairIterator(m);if !k{return nil,false}
    return &sourceDomainDepthFlatIterator{outer:outer,apply:f,status:-1},true
}
func(i *sourceDomainDepthFlatIterator)hasNext()(bool,bool){
    if i==nil{return false,false}
    if i.status!=-1{return i.status==1,true}
    for{
        more,k:=i.inner.HasNext();if !k{return false,false};if more{i.status=1;return true,true}
        pending,k:=i.outer.HasNext();if !k{return false,false};if !pending{i.status=0;i.inner=nil;return false,true}
        // Original nextCur clears prior cur, invokes actual fresh
        // outer binding callback, then independently opens inner iterator.
        i.inner=nil
        p,k:=i.outer.Next();if !k||p==nil||!sourceDomainTypeKeyKnown(p.Key){return false,false}
        m,k:=i.apply(p.Value);if !k{return false,false}
        i.inner,k=scalachamp.NewSourceMapPairIterator(m);if !k{return false,false}
        i.status=-1
    }
}
func(i *sourceDomainDepthFlatIterator)next()(*scalachamp.SourceMapPair[*TypeVar,int32],bool){
    more,k:=i.hasNext();if !k||!more{return nil,false};i.status=-1;return i.inner.Next()
}
func sourceDomainDepthCompactMapFlatMap(m scalachamp.Map[*TypeVar,Type],ops *scalachamp.MapOps[*TypeVar,int32],f func(Type)(sourceDomainLuggageMap,bool))(sourceDomainLuggageMap,bool){
    var no sourceDomainLuggageMap
    if !m.Valid()||m.Factory()!=scalachamp.SmallMapFactory||ops==nil||f==nil{return no,false}
    // Original MapOps.flatMap creates View.FlatMap; Map.from's first
    // case invokes actual View.FlatMap.isEmpty (iterator.isEmpty).
    // This can independently evaluate original callbacks; do not reuse
    // that iterator or cache its completed inner maps for the next demand.
    first,k:=sourceDomainDepthFlatOpen(m,f);if !k{return no,false}
    more,k:=first.hasNext();if !k{return no,false};if !more{return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)}
    builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
    second,k:=sourceDomainDepthFlatOpen(m,f);if !k{return no,false}
    for{more,k:=second.hasNext();if !k{return no,false};if !more{break};p,k:=second.next();if !k||p==nil||!builder.Add(p.Key,p.Value){return no,false}}
    return builder.Result(),true
}
