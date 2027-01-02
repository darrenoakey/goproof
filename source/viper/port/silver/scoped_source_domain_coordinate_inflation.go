// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.scala264–272 tc2InflationMap.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
func sourceDomainInflationDepth(w *sourceDomainCoordinateWorklist,tc TypeCoordinate,t Type)(int32,bool){
    if w==nil||w.self!=w||!sourceDomainCoordinateKnown(tc){return 0,false}
    depths,k:=sourceDomainGetFTVDepths(t,w.luggageOps,make(map[Type]bool));if !k{return 0,false}
    // Non-pair Map.map returns actual Iterable/List. Map0's generic
    // View.Map knownSize0 returns Nil; positive compact/HashMap use
    // actual StrictOptimizedIterableOps.map List builder before iterator.
    var expanded sourcewriterlist.List[int32]
    if depths.Factory()==scalachamp.SmallMapFactory&&depths.Len()==0{expanded=sourcewriterlist.Nil[int32]()}else{
        expanded,k=sourcewriterlist.BuildAppendOnlyListBuffer(func(add func(int32)bool)bool{
            it,k:=scalachamp.NewSourceMapPairIterator(depths);if !k{return false}
            for{
                more,k:=it.HasNext();if !k{return false};if !more{return true}
                p,k:=it.Next();if !k||p==nil{return false}
                // Original each pair independently tcLuggage(tc)
                // then map.apply(ftv), not a hoisted luggage lookup.
                current,found,k:=w.luggage.Get(tc);if !k||!found{return false}
                existing,k:=current.ApplyQualified(p.Key);if !k||!add(p.Value+existing){return false}
            }
        });if !k{return 0,false}
    }
    // Original complete map before Seq(0) fresh List, then strict
    // List.concat and original independently traversed max.
    zero:=sourcewriterlist.Cons(int32(0),sourcewriterlist.Nil[int32]())
    both:=sourcewriterlist.Concat(expanded,zero);if !both.Known(){return 0,false}
    return sourceDomainDepthListMax(both)
}
func sourceDomainInflationMap(w *sourceDomainCoordinateWorklist,tc TypeCoordinate,t Type)(sourceDomainLuggageMap,bool){
    var no sourceDomainLuggageMap
    if w==nil||w.self!=w||!sourceDomainGroundTypeKnown(t){return no,false}
    d,yes:=t.(*DomainType);if !yes{
        // Original Seq() case then toMap canonical empty.
        return scalachamp.EmptyMap(w.luggageOps,scalachamp.SmallMapFactory)
    }
    full,k:=sourceDomainTypeFullMapView(d);if !k{return no,false}
    // Original actual pair-returning Map.map selected compact View.Map
    // from or concrete HashMap strict builder. Fresh pair retained.
    var result sourceDomainLuggageMap
    if full.Factory()==scalachamp.SmallMapFactory&&full.Len()==0{
        result,k=scalachamp.EmptyMap(w.luggageOps,scalachamp.SmallMapFactory);if !k{return no,false}
    }else{
        builder,k:=scalachamp.NewMapBuilder(w.luggageOps,full.Factory());if !k{return no,false}
        it,k:=scalachamp.NewSourceMapPairIterator(full);if !k{return no,false}
        for{more,k:=it.HasNext();if !k{return no,false};if !more{break};p,k:=it.Next();if !k||p==nil{return no,false};depth,k:=sourceDomainInflationDepth(w,tc,p.Value);if !k{return no,false};pair:=&sourceDomainLuggagePair{p.Key,depth};if !builder.Add(pair.key,pair.depth){return no,false}}
        result=builder.Result()
    }
    // Actual result.toMap invokes immutable Map.from: empty first,
    // otherwise retain exact admitted immutable Map owner.
    return scalachamp.MapFrom(result,scalachamp.SmallMapFactory)
}
