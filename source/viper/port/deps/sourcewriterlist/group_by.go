// Source: Scala 2.13.18 IterableOps.groupBy and
// StrictOptimizedIterableOps.collect, mutable.HashMap / ListBuffer.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/scalachamp"
// Actual List.groupBy uses original mutable HashMap of fresh
// per-key List builders, then separate immutable HashMap.updated.
func GroupBy[A,K any](v List[A],keys *scalachamp.Ops[K],key func(A)(K,bool))(scalachamp.Map[K,List[A]],bool){
    var no scalachamp.Map[K,List[A]]
    if !v.Known()||key==nil{return no,false}
    m,k:=scalachamp.NewSourceMutableLookupMap[K,*sourceAppendOnlyListBuffer[A]](keys);if !k{return no,false}
    it,k:=NewSourceListIterator(v);if !k{return no,false}
    for{
        more,k:=it.HasNext();if !k{return no,false};if !more{break}
        elem,k:=it.Next();if !k{return no,false}
        name,k:=key(elem);if !k{return no,false}
        b,k:=m.GetOrElseUpdate(name,func()(*sourceAppendOnlyListBuffer[A],bool){return &sourceAppendOnlyListBuffer[A]{},true})
        if !k||b==nil{return no,false}
        // Actual newSpecificBuilder.addOne fresh unpublished cons.
        if !b.addOne(elem){return no,false}
    }
    ops,k:=scalachamp.NewMapOps[K,List[A]](keys,Same[A,A]);if !k{return no,false}
    result,k:=scalachamp.EmptyMap(ops,scalachamp.HashMapFactory);if !k{return no,false}
    k=m.IteratePairs(func(p *scalachamp.SourceMutableMapPair[K,*sourceAppendOnlyListBuffer[A]])bool{
        // Original mapIt.next tuple before b.result, update then
        // next iterator demand. Private builder cannot escape.
        b:=p.Value();if b==nil{return false}
        list:=b.result()
        var known bool
        result,known=result.Updated(p.Key(),list)
        return known
    })
    if !k{return no,false}
    return result,true
}
type sourceGroupPair[K,A any] struct{key K;value List[A]}
// Original groupBy(...).collect non-pair result uses generic
// immutable Iterable (= List) strict collect builder. Map iterator
// supplies fresh Tuple2; selected value is retained unchanged.
func CollectGroups[K,A any](m scalachamp.Map[K,List[A]],predicate func(List[A])(bool,bool))(List[List[A]],bool){
    if predicate==nil{return List[List[A]]{},false}
    var out listBuilder[List[A]]
    if !m.Each(func(e scalachamp.MapEntry[K,List[A]])bool{
        pair:=&sourceGroupPair[K,A]{e.Key,e.Value}
        if !pair.value.Known(){return false}
        keep,k:=predicate(pair.value);if !k{return false}
        if keep{out.add(pair.value)}
        return true
    }){return List[List[A]]{},false}
    return out.finish(),true
}
