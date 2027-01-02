// Source: Scala 2.13.18 collection.Map.equals, immutable HashMap.scala
// 276–290,1316–1342,1986–2003,2155–2167, ChampCommon.scala195–250.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package scalachamp

// Actual immutable source map product law selected by one shared exact
// key/value Ops capability, e.g. the source TypeVar MapN carrier.
// Distinct callback capabilities cannot be inferred from key type alone.
func SourceMapValueEqual[K,V any](a,b Map[K,V],equalValue func(V,V)(bool,bool))(bool,bool){
    if !a.Valid()||!b.Valid()||a.ops!=b.ops||equalValue==nil{return false,false}
    if a.hashed&&b.hashed{return equalSourceMapValueNodes(a.root,b.root,a.ops,equalValue)}
    // collection.Map.equals: left forall, right getOrElse value compared
    // to left value. The input carrier does not retain compact map identity.
    if a.Len()!=b.Len(){return false,true}
    same,known:=true,true
    a.Each(func(p MapEntry[K,V])bool{
        value,found,ok:=b.Get(p.Key)
        if !ok{known=false;return false}
        if !found{same=false;return false}
        same,known=equalValue(value,p.Value)
        return known&&same
    })
    return same,known
}

func equalSourceMapValueNodes[K,V any](a,b *mapNode[K,V],ops *MapOps[K,V],equalValue func(V,V)(bool,bool))(bool,bool){
    if a==b{return true,true}
    if a==nil||b==nil{return false,true}
    if a.collision!=b.collision{return false,true}
    if a.collision{
        // HashCollisionMapNode.equals: improved hash and content length,
        // left iterator, right indexOf (stored key first), left value == right.
        // Do not compare collision payload sequences by position.
        if a.collisionHash!=b.collisionHash||len(a.data)!=len(b.data){return false,true}
        for _,p:=range a.data{
            i,known:=mapCollisionIndex(b,ops,p.entry.Key)
            if !known{return false,false}
            if i<0{return false,true}
            same,known:=equalValue(p.entry.Value,b.data[i].entry.Value)
            if !known||!same{return same,known}
        }
        return true,true
    }
    if a.cached!=b.cached||a.nodeMap!=b.nodeMap||a.dataMap!=b.dataMap||a.size!=b.size{return false,true}
    if len(a.data)!=len(b.data)||len(a.children)!=len(b.children){return false,false}
    // All originalHashes first; then physical content array, interleaved
    // key/value ascending and child pointers in reverse partition order.
    for i,p:=range a.data{if p.raw!=b.data[i].raw{return false,true}}
    for i,p:=range a.data{
        q:=b.data[i]
        same,known:=ops.keys.equal(p.entry.Key,q.entry.Key)
        if !known||!same{return same,known}
        same,known=equalValue(p.entry.Value,q.entry.Value)
        if !known||!same{return same,known}
    }
    for i:=len(a.children)-1;i>=0;i--{
        same,known:=equalSourceMapValueNodes(a.children[i],b.children[i],ops,equalValue)
        if !known||!same{return same,known}
    }
    return true,true
}

// Source Map hash callback receives the source raw key hash, not improved
// hash. Compact Map1–4 hash each key in declaration order. Promoted
// HashMap uses cached originalHash, and its reverse iterator traverses
// both bitmap and collision payloads in reverse source order.
func SourceMapEachForHash[K,V any](m Map[K,V],f func(uint32,V)bool)bool{
    if !m.Valid()||f==nil{return false}
    if !m.hashed{
        return m.Each(func(p MapEntry[K,V])bool{
            raw,known:=m.ops.keys.hash(p.Key)
            return known&&f(raw,p.Value)
        })
    }
    return visitSourceMapHash(m.root,f)
}
func visitSourceMapHash[K,V any](n *mapNode[K,V],f func(uint32,V)bool)bool{
    if n==nil{return true}
    for i:=len(n.children)-1;i>=0;i--{if !visitSourceMapHash(n.children[i],f){return false}}
    for i:=len(n.data)-1;i>=0;i--{p:=n.data[i];if !f(p.raw,p.entry.Value){return false}}
    return true
}
