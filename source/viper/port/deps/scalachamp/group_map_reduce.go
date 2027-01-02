// Source: Scala 2.13.18 Iterable.scala:625–638 groupMapReduce,
// mutable.HashMap.scala get/put/put0 and immutable.Map.scala from/Builder.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package scalachamp

// GroupMapReduceVector is the actual strict source Vector groupMapReduce
// algorithm, unlike getOrElseUpdate-based groupMap/groupBy. Its mutable
// map get precedes f and reduction; every iteration then performs a new
// put, including duplicate keys. Source put0 checks growth BEFORE its
// second key hash, even when it ultimately replaces an existing value.
// Final m.to(immutable.Map) uses the small-map factory builder, traversing
// the actual mutable HashMap iterator order and computing fresh key hashes
// only when demanded by that immutable builder.
func GroupMapReduceVector[A,K,V any](values []A,ops *MapOps[K,V],
    key func(A)(K,bool),value func(A)(V,bool),reduce func(V,V)(V,bool),
) (Map[K,V],bool){
    var zero Map[K,V]
    if !ops.valid()||key==nil||value==nil||reduce==nil{return zero,false}
    m:=&groupTable[K,V]{table:make([]*groupNode[K,V],16),threshold:12,keys:ops.keys}
    for _,elem:=range values{
        k,ok:=key(elem);if !ok{return zero,false}
        raw,ok:=m.keys.hash(k);if !ok{return zero,false}
        h:=mutableImprove(raw)
        n,ok:=m.find(k,h,m.bucket(h));if !ok{return zero,false}
        var prior V
        if n!=nil{
            if n.vector==nil||len(n.vector.values)!=1{return zero,false}
            // Actual get returns Some of the currently retained value
            // before evaluating f, not a later read from the table.
            prior=n.vector.values[0]
        }
        v,ok:=value(elem);if !ok{return zero,false}
        if n!=nil{v,ok=reduce(prior,v);if !ok{return zero,false}}
        // Source mutable.Map.put delegates to put0(key,value,getOld=true).
        // It grows based on contentSize regardless of membership, then
        // recomputes hash and traverses the current bucket; the original
        // key representative remains on duplicate replacement.
        if m.size+1>=m.threshold{m.grow()}
        raw,ok=m.keys.hash(k);if !ok{return zero,false}
        h=mutableImprove(raw)
        if !m.put(k,h,m.bucket(h),&groupVector[V]{values:[]V{v}}){return zero,false}
    }
    out,ok:=NewMapBuilder(ops,SmallMapFactory);if !ok{return zero,false}
    // HashMap iterator advances bucket/chain order. It emits actual
    // retained key/value representatives to MapBuilderImpl.addOne.
    for i:=0;i<len(m.table);i++{
        for n:=m.table[i];n!=nil;{
            k,cell:=n.key,n.vector
            n=n.next
            if cell==nil||len(cell.values)!=1||!out.Add(k,cell.values[0]){return zero,false}
        }
    }
    return out.Result(),true
}
