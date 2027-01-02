// Source: Scala 2.13.18 immutable HashMap.scala lines 377-378, 1174-1207,
// 1971-1983 and immutable Map.scala Map1/2/3/4.transform.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
// Dormant typed transformation substrate. No caller in active Gobra.
package scalachamp

// mapTransformNode preserves shape, original hashes, key representative,
// payload order and child order. The bool before known reports whether the
// source's erased-reference node identity changes. Typed native nodes cannot
// share storage across different value instantiations; the owner receives
// this identity information explicitly rather than a fabricated reference.
// Reference identity must be reviewed by the caller, not structural equality.
func mapTransformNode[K,V,W any](n *mapNode[K,V],f func(K,V)(W,bool),sameNewOld func(W,V)(bool,bool),sameOldNew func(V,W)(bool,bool)) (*mapNode[K,W],bool,bool) {
    if n==nil{return nil,false,true}
    ds:=make([]mapItem[K,W],0,len(n.data))
    changed:=false
    for _,d:=range n.data{
        w,ok:=f(d.entry.Key,d.entry.Value)
        if !ok{return nil,false,false}
        ds=append(ds,mapItem[K,W]{entry:MapEntry[K,W]{Key:d.entry.Key,Value:w},raw:d.raw})
        // BitmapIndexedMapNode checks newValue eq oldValue only until its
        // first clone. HashCollisionMapNode anyChanges ||= old eq new
        // likewise short-circuits once a changed value was found.
        if !changed{
            var same,known bool
            if n.collision{same,known=sameOldNew(d.entry.Value,w)}else{same,known=sameNewOld(w,d.entry.Value)}
            if !known{return nil,false,false}
            changed=!same
        }
    }
    if n.collision{return mapCollision(ds,n.collisionHash),changed,true}
    cs:=make([]*mapNode[K,W],0,len(n.children))
    for _,c:=range n.children{
        child,different,ok:=mapTransformNode(c,f,sameNewOld,sameOldNew)
        if !ok{return nil,false,false}
        cs=append(cs,child)
        changed=changed||different
    }
    return mapBitmap(n.dataMap,n.nodeMap,ds,cs),changed,true
}

// MapTransform computes the exact source value transformation and reports
// source collection reference reuse as a separate flag. The result's
// collection shape is always preserved, even for a small or empty HashMap.
// The owner must honour the reuse flag where collection reference identity
// itself is observed. Otherwise the returned typed carrier has the same
// entries, order, keys and all source hash metadata.
// No key hash/equality callbacks are invoked by transform.
func MapTransform[K,V,W any](src Map[K,V],ops *MapOps[K,W],f func(K,V)(W,bool),sameNewOld func(W,V)(bool,bool),sameOldNew func(V,W)(bool,bool)) (Map[K,W],bool,bool) {
    if !src.Valid()||!ops.valid()||ops.keys!=src.ops.keys||f==nil||sameNewOld==nil||sameOldNew==nil{return Map[K,W]{},false,false}
    out:=Map[K,W]{ops:ops,hashed:src.hashed}
    if src.hashed{
        n,changed,ok:=mapTransformNode(src.root,f,sameNewOld,sameOldNew)
        if !ok{return Map[K,W]{},false,false}
        out.root=n
        return out,!changed,true
    }
    // Map1–4 first evaluate every value transform, then compare reference
    // identities in order with short-circuit conjunction.
    out.small=make([]MapEntry[K,W],0,len(src.small))
    for _,d:=range src.small{
        w,ok:=f(d.Key,d.Value);if !ok{return Map[K,W]{},false,false}
        out.small=append(out.small,MapEntry[K,W]{Key:d.Key,Value:w})
    }
    for i,d:=range src.small{
        same,ok:=sameNewOld(out.small[i].Value,d.Value)
        if !ok{return Map[K,W]{},false,false}
        if !same{return out,false,true}
    }
    return out,true,true
}
