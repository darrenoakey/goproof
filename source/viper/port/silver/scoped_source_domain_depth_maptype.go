// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.getFTVDepths selected MapType branch.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceDomainDepthOptionList(m sourceDomainLuggageMap,k *TypeVar)(sourcewriterlist.List[int32],bool){
    var no sourcewriterlist.List[int32]
    v,found,known:=m.Get(k);if !known{return no,false}
    option:=sourceoption.None[int32]();if found{option=sourceoption.Some(v)}
    if option.IsEmpty(){return sourcewriterlist.Nil[int32](),true}
    // Original new ::(this.get,Nil), retained signed logical Int.
    return sourcewriterlist.Cons(option.Get(),sourcewriterlist.Nil[int32]()),true
}
func sourceDomainDepthListMax(xs sourcewriterlist.List[int32])(int32,bool){
    if !xs.Known()||xs.IsEmpty(){return 0,false}
    // Original List positive knownSize=-1 then reduceLeftIterator:
    // first hasNext/next, subsequent hasNext then next and ord.max.
    it,k:=sourcewriterlist.NewSourceListIterator(xs);if !k{return 0,false}
    more,k:=it.HasNext();if !k||!more{return 0,false};acc,k:=it.Next();if !k{return 0,false}
    for{more,k:=it.HasNext();if !k{return 0,false};if !more{return acc,true};v,k:=it.Next();if !k{return 0,false};if v>acc{acc=v}}
}
func sourceDomainDepthPairOps()(*scalachamp.Ops[*sourceDomainLuggagePair],bool){
    known:=func(p *sourceDomainLuggagePair)bool{return p!=nil&&sourceDomainTypeKeyKnown(p.key)}
    return scalachamp.NewOps(func(p *sourceDomainLuggagePair)(uint32,bool){
        if !known(p){return 0,false};key,k:=SourceTypeHash(p.key);if !k{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("Tuple2",key,uint32(p.depth))
    },func(a,b *sourceDomainLuggagePair)(bool,bool){
        if !known(a)||!known(b){return false,false};if a==b{return true,true};eq,k:=SourceTypeEqual(a.key,b.key);return eq&&a.depth==b.depth,k
    },func(a,b *sourceDomainLuggagePair)(bool,bool){return a==b,known(a)&&known(b)})
}
func sourceDomainDepthMapType(x *MapType,ops *scalachamp.MapOps[*TypeVar,int32],recur func(Type)(sourceDomainLuggageMap,bool))(sourceDomainLuggageMap,bool){
    var no sourceDomainLuggageMap
    if !sourceDomainGroundTypeKnown(x)||ops==nil||recur==nil{return no,false}
    // Original complete independent key recursion/map then value recursion/map.
    keys,k:=recur(x.KeyType());if !k{return no,false}
    keys,k=sourceDomainDepthIncrement(keys,ops);if !k{return no,false}
    values,k:=recur(x.ValueType());if !k{return no,false}
    values,k=sourceDomainDepthIncrement(values,ops);if !k{return no,false}
    keyOps,k:=sourceDomainTypeKeyOps();if !k{return no,false}
    union,k:=scalachamp.SourceMapKeySetUnion(keys,values,keyOps);if !k{return no,false}
    // Original Set.map: canonical EmptySet View knownSize0; positive
    // compact or concrete HashSet strict builder and actual iterator.
    pairOps,k:=sourceDomainDepthPairOps();if !k{return no,false}
    var mapped scalachamp.Set[*sourceDomainLuggagePair]
    if union.Factory()==scalachamp.SetFactory&&union.Len()==0{
        mapped,k=scalachamp.Empty(pairOps,scalachamp.SetFactory);if !k{return no,false}
    }else{
        builder,k:=scalachamp.NewBuilder(pairOps,union.Factory());if !k{return no,false}
        it,k:=scalachamp.NewSourceSetIterator(union);if !k{return no,false}
        for{
            more,k:=it.HasNext();if !k{return no,false};if !more{break}
            tv,k:=it.Next();if !k{return no,false}
            left,k:=sourceDomainDepthOptionList(keys,tv);if !k{return no,false}
            right,k:=sourceDomainDepthOptionList(values,tv);if !k{return no,false}
            both:=sourcewriterlist.Concat(left,right);if !both.Known(){return no,false}
            depth,k:=sourceDomainDepthListMax(both);if !k{return no,false}
            if !builder.Add(&sourceDomainLuggagePair{tv,depth}){return no,false}
        }
        mapped=builder.Result()
    }
    // Original full mapped Set before independent toMap. Map.from
    // recognizes empty Iterable, otherwise fresh builder and iterator.
    if mapped.Len()==0{return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)}
    builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
    it,k:=scalachamp.NewSourceSetIterator(mapped);if !k{return no,false}
    for{more,k:=it.HasNext();if !k{return no,false};if !more{break};pair,k:=it.Next();if !k||pair==nil||!builder.Add(pair.key,pair.depth){return no,false}}
    return builder.Result(),true
}
