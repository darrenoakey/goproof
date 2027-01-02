// Source: Scala 2.13.18 Iterable.scala groupMap and mutable.HashMap.scala.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package scalachamp

// GroupMapSet follows the source groupMap on an admitted immutable Set.
// The mutable grouping table is the already reviewed HashMap substrate,
// with a single retained source Set builder per key. On every source
// element evaluate key, mutable getOrElseUpdate, then value and addOne.
// The builder factory is the actual source Set's factory, not the
// cardinality of the eventual group. Emit via mutable HashMap.foreach
// into immutable Map.empty.updated, not groupBy's HashMap factory or
// MapBuilder's distinct duplicate replacement path.
func GroupMapSet[A,K,V any](src Set[A],mapOps *MapOps[K,Set[V]],valueOps *Ops[V],
    key func(A)(K,bool),value func(A)(V,bool),
) (Map[K,Set[V]],bool) {
    var zero Map[K,Set[V]]
    if !src.Valid()||!mapOps.valid()||!valueOps.valid()||key==nil||value==nil{return zero,false}
    m:=&groupTable[K,*Builder[V]]{table:make([]*groupNode[K,*Builder[V]],16),threshold:12,keys:mapOps.keys}
    if !src.Each(func(a A)bool{
        k,ok:=key(a);if !ok{return false}
        raw,ok:=mapOps.keys.hash(k);if !ok{return false}
        h:=mutableImprove(raw);i:=m.bucket(h)
        node,ok:=m.find(k,h,i);if !ok{return false}
        var b *Builder[V]
        if node!=nil{
            // The table's value is the one source Builder object,
            // represented in the existing generic groupVector cell.
            if node.vector==nil||len(node.vector.values)!=1{return false}
            b=node.vector.values[0]
        }else{
            // Actual by-name default allocation precedes grow/put0 and
            // its repeated mutable equality scan, just like groupBy.
            b,ok=NewBuilder(valueOps,src.Factory());if !ok{return false}
            cell:=&groupVector[*Builder[V]]{values:[]*Builder[V]{b}}
            if m.size+1>=m.threshold{m.grow();i=m.bucket(h)}
            if !m.put(k,h,i,cell){return false}
        }
        // f(elem) is evaluated only AFTER the builder was selected/created.
        v,ok:=value(a);if !ok{return false}
        return b.Add(v)
    }){return zero,false}
    result,ok:=EmptyMap(mapOps,SmallMapFactory)
    if !ok{return zero,false}
    // Source mutable HashMap.foreach is ascending table bucket order,
    // then node-chain order. Finish each builder immediately before
    // immutable Map.updated recomputes the source key hash if needed.
    for i:=0;i<len(m.table);i++{
        for n:=m.table[i];n!=nil;n=n.next{
            if n.vector==nil||len(n.vector.values)!=1{return zero,false}
            b:=n.vector.values[0]
            result,ok=result.Updated(n.key,b.Result());if !ok{return zero,false}
        }
    }
    return result,true
}


// GroupMapVector is Iterable.groupMap specialized to the actual strict
// immutable Vector source. Its value callback runs only after key hash,
// equality lookup and retained builder creation/update. The group table is
// exactly the reviewed mutable HashMap insertion-only source substrate.
// Emission is foreach into immutable Map.empty.updated, not groupBy's
// HashMap factory. Source Vector reference identity is not inferred; this
// producer's group keys are distinct on emission, so no value-reference
// comparison is needed.
func GroupMapVector[A,K,V any](values []A,mapOps *MapOps[K,[]V],
    key func(A)(K,bool),value func(A)(V,bool),
) (Map[K,[]V],bool) {
    var zero Map[K,[]V]
    if !mapOps.valid()||key==nil||value==nil{return zero,false}
    m:=&groupTable[K,V]{table:make([]*groupNode[K,V],16),threshold:12,keys:mapOps.keys}
    for _,elem:=range values {
        k,ok:=key(elem)
        if !ok{return zero,false}
        raw,ok:=m.keys.hash(k)
        if !ok{return zero,false}
        h:=mutableImprove(raw)
        i:=m.bucket(h)
        node,ok:=m.find(k,h,i)
        if !ok{return zero,false}
        var builder *groupVector[V]
        if node!=nil {
            builder=node.vector
            if builder==nil{return zero,false}
        } else {
            builder=&groupVector[V]{}
            if m.size+1>=m.threshold {m.grow();i=m.bucket(h)}
            if !m.put(k,h,i,builder){return zero,false}
        }
        v,ok:=value(elem)
        if !ok{return zero,false}
        builder.values=append(builder.values,v)
    }
    result,ok:=EmptyMap(mapOps,SmallMapFactory)
    if !ok{return zero,false}
    for i:=0;i<len(m.table);i++ {
        for node:=m.table[i];node!=nil;node=node.next {
            if node.vector==nil{return zero,false}
            owned:=append([]V(nil),node.vector.values...)
            result,ok=result.Updated(node.key,owned)
            if !ok{return zero,false}
        }
    }
    return result,true
}
