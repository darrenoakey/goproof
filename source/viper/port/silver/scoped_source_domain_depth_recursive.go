// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.scala360–374 getFTVDepths.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceDomainGetFTVDepths(t Type,ops *scalachamp.MapOps[*TypeVar,int32],active map[Type]bool)(sourceDomainLuggageMap,bool){
    var no sourceDomainLuggageMap
    if !sourceDomainGroundTypeKnown(t)||ops==nil||active[t]{return no,false}
    active[t]=true;defer delete(active,t)
    recur:=func(t Type)(sourceDomainLuggageMap,bool){return sourceDomainGetFTVDepths(t,ops,active)}
    switch x:=t.(type){
    case *DomainType:
        // Original full retained typVarsMap then its actual concrete
        // Map.flatMap. Each callback independently getFTVDepths then map.
        m,k:=sourceDomainTypeFullMapView(x);if !k{return no,false}
        callback:=func(t Type)(sourceDomainLuggageMap,bool){
            inner,k:=recur(t);if !k{return no,false};return sourceDomainDepthIncrement(inner,ops)
        }
        if m.Factory()==scalachamp.HashMapFactory{return sourceDomainDepthHashedMapFlatMap(m,ops,callback)}
        return sourceDomainDepthCompactMapFlatMap(m,ops,callback)
    case CollectionType:
        inner,k:=recur(x.ElementType());if !k{return no,false}
        return sourceDomainDepthIncrement(inner,ops)
    case *MapType:return sourceDomainDepthMapType(x,ops,recur)
    case *TypeVar:
        // Actual singleton Map(tv -> 0), fresh Tuple2 before factory
        // builder. Retained logical Int value, not synthesized key.
        pair:=&sourceDomainLuggagePair{x,0}
        builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k||!builder.Add(pair.key,pair.depth){return no,false}
        return builder.Result(),true
    case BuiltInType:return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
    default:return no,false
    }
}
