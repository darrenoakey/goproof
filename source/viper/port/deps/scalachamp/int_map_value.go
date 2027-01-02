// Source: Scala 2.13.18 collection.Map.equals, immutable HashMap.scala
// 276–290,1316–1342,2155–2167, ChampCommon.scala195–250.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package scalachamp

// Int32MapValueEqual admits only the exact Int key law used by the
// ClosureSpec source carrier. Distinct Int values have distinct raw
// hashes and improve is bijective (odd multipliers, xor shifts), so
// source hash collisions are unreachable in these maps.
func Int32MapValueEqual[V any](a,b Map[int32,V],equalValue func(V,V)(bool,bool))(bool,bool){
    if !a.Valid()||!b.Valid()||a.ops!=b.ops||equalValue==nil{return false,false}
    if a.hashed&&b.hashed{return equalInt32MapNodes(a.root,b.root,equalValue)}
    // Map.equals for non-HashMap pair: left forall, right.getOrElse
    // value compares to left value, not the opposite direction.
    if a.Len()!=b.Len(){return false,true}
    same,known:=true,true
    a.Each(func(p MapEntry[int32,V])bool{
        value,found,ok:=b.Get(p.Key)
        if !ok{known=false;return false}
        if !found{same=false;return false}
        same,known=equalValue(value,p.Value)
        return known&&same
    })
    return same,known
}

func equalInt32MapNodes[V any](a,b *mapNode[int32,V],equalValue func(V,V)(bool,bool))(bool,bool){
    // Root/node identity can be retained by immutable map snapshots.
    if a==b{return true,true}
    if a==nil||b==nil{return false,true}
    if a.collision||b.collision{return false,false}
    if a.cached!=b.cached||a.nodeMap!=b.nodeMap||a.dataMap!=b.dataMap||a.size!=b.size{return false,true}
    // Scala first checks the entire originalHashes array.
    if len(a.data)!=len(b.data)||len(a.children)!=len(b.children){return false,false}
    for i,p:=range a.data{if p.raw!=b.data[i].raw{return false,true}}
    // Actual content array consists of interleaved payload key/value
    // in ascending partition, then child references in reverse partition.
    for i,p:=range a.data{
        q:=b.data[i]
        if p.entry.Key!=q.entry.Key{return false,true}
        same,known:=equalValue(p.entry.Value,q.entry.Value)
        if !known||!same{return same,known}
    }
    for i:=len(a.children)-1;i>=0;i--{
        same,known:=equalInt32MapNodes(a.children[i],b.children[i],equalValue)
        if !known||!same{return same,known}
    }
    return true,true
}

// Map hash callback order: compact Map1–4 declaration order, promoted
// HashMap uses MapKeyValueTupleHashIterator (ChampBaseReverseIterator).
// These are value projections; no tuple or boxed key identity inferred.
func Int32MapEachForHash[V any](m Map[int32,V],f func(int32,V)bool)bool{
    if !m.Valid()||f==nil{return false}
    if !m.hashed{return m.Each(func(p MapEntry[int32,V])bool{return f(p.Key,p.Value)})}
    return visitInt32MapHash(m.root,f)
}
func visitInt32MapHash[V any](n *mapNode[int32,V],f func(int32,V)bool)bool{
    if n==nil{return true}
    if n.collision{return false}
    for i:=len(n.children)-1;i>=0;i--{if !visitInt32MapHash(n.children[i],f){return false}}
    for i:=len(n.data)-1;i>=0;i--{p:=n.data[i];if !f(p.entry.Key,p.entry.Value){return false}}
    return true
}
