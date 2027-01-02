// Source Scala 2.13.18 collection.Map/Set and immutable Map/HashMap
// actual keySet.intersect without a toSet conversion. Apache License 2.0.
package scalachamp
type SourceMapKeySetIntersectionResult[K,V any]struct{
    set Set[K]
    hashed Map[K,V]
}
func SourceMapKeySetIntersection[K,L,R any](left Map[K,L],right Map[K,R])(SourceMapKeySetIntersectionResult[K,L],bool){
    var no SourceMapKeySetIntersectionResult[K,L]
    if !left.Valid()||!right.Valid()||left.ops.keys!=right.ops.keys{return no,false}
    // Actual left keySet.filter(right). HashKeySet delegates
    // to owning map.filter; fresh Set.empty if filtered Map empty.
    if left.hashed{
        filtered,known:=left.Filter(func(p MapEntry[K,L])(bool,bool){return right.Contains(p.Key)},false)
        if !known{return no,false}
        if filtered.Len()!=0{return SourceMapKeySetIntersectionResult[K,L]{hashed:filtered},true}
        empty,known:=Empty(left.ops.keys,SetFactory)
        return SourceMapKeySetIntersectionResult[K,L]{set:empty},known
    }
    // Compact ImmutableKeySet generic filter through Set factory.
    builder,known:=NewBuilder(left.ops.keys,SetFactory);if !known{return no,false}
    if !left.Each(func(p MapEntry[K,L])bool{
        found,known:=right.Contains(p.Key);if !known{return false}
        return !found||builder.Add(p.Key)
    }){return no,false}
    return SourceMapKeySetIntersectionResult[K,L]{set:builder.Result()},true
}
func(r SourceMapKeySetIntersectionResult[K,V])Each(f func(K)bool)bool{
    if f==nil||r.set.Valid()==r.hashed.Valid(){return false}
    if r.set.Valid(){return r.set.Each(f)}
    // Actual HashKeySet iterator retains selected filtered Map key order.
    return r.hashed.Each(func(p MapEntry[K,V])bool{return f(p.Key)})
}
