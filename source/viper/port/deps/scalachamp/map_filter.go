// Source: Scala 2.13.18 immutable HashMap.scala:380-385,1634-1848,
// 2078-2088 and immutable Map.scala:282-283,364-375,470-484,593-610.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
// Dormant typed source Map filter/filterNot; no active consumer.
package scalachamp

// mapFilterNode deliberately visits mixed payload/node bit positions in
// increasing order, unlike the ordinary CHAMP iterator (all payloads
// first, then recursive children). Original hashes and bindings are
// retained; no key hash/equality or value identity callback is invoked.
func mapFilterNode[K,V any](n *mapNode[K,V],pred func(MapEntry[K,V])(bool,bool),flipped bool) (*mapNode[K,V],bool) {
    if n==nil{return nil,true}
    if n.collision {
        // The source collision content is a Vector of bindings. Its
        // filterImpl visits entries in vector order, keeps the original
        // key representatives and raw hash, and inlines a singleton
        // with its root-level mask before the parent migrates it.
        var kept []mapItem[K,V]
        for _,d:=range n.data{
            pass,known:=pred(d.entry);if !known{return nil,false}
            if pass!=flipped{kept=append(kept,d)}
        }
        switch len(kept){
        case 0:return nil,true
        case 1:return mapSingleton(kept[0],0),true
        default:
            if len(kept)==n.size{return n,true}
            return mapCollision(kept,n.collisionHash),true
        }
    }
    if n.size==1 {
        // Source BitmapIndexedMapNode size-one case has one inlined
        // payload and returns this or the canonical empty node.
        pass,known:=pred(n.data[0].entry);if !known{return nil,false}
        if pass!=flipped{return n,true}
        return nil,true
    }
    var dm,nm uint32
    var data []mapItem[K,V]
    var children []*mapNode[K,V]
    size:=0
    // For a payload-only node this is the original occupied data bits;
    // for a mixed node it interleaves payload and recursive child
    // predicates at their actual original bits. Construction accumulates
    // the separate ordered typed arrays, corresponding to Scala's
    // forward data content and reverse physical child storage.
    for all:=n.dataMap|n.nodeMap;all!=0;all&=all-1{
        bit:=all&(0-all)
        if n.dataMap&bit!=0{
            d:=n.data[index(n.dataMap,bit)]
            pass,known:=pred(d.entry);if !known{return nil,false}
            if pass!=flipped{dm|=bit;data=append(data,d);size++}
        } else {
            c,known:=mapFilterNode(n.children[index(n.nodeMap,bit)],pred,flipped)
            if !known{return nil,false}
            size+=mapSize(c)
            switch mapSize(c){
            case 0: // drop empty filtered child
            case 1:
                // Singleton child becomes a parent payload at the old
                // child bit, retaining the exact binding and raw hash.
                dm|=bit;data=append(data,c.data[0])
            default:
                nm|=bit;children=append(children,c)
            }
        }
    }
    if size==0{return nil,true}
    if size==n.size{return n,true}
    return mapBitmap(dm,nm,data,children),true
}

// Filter is immutable Map.filter (flipped=false) or filterNot (true).
// HashMap remains the HashMap factory even when empty or shrunk below
// five; Map0-4 keep compact insertion order and the original carrier
// when all bindings pass. A technical predicate refusal returns unknown,
// never a partial published collection; no source callbacks are replayed.
func (m Map[K,V]) Filter(pred func(MapEntry[K,V])(bool,bool),flipped bool) (Map[K,V],bool) {
    if !m.Valid()||pred==nil{return Map[K,V]{},false}
    if m.hashed{
        n,known:=mapFilterNode(m.root,pred,flipped)
        if !known{return Map[K,V]{},false}
        m.root=n
        return m,true
    }
    var kept []MapEntry[K,V]
    for _,d:=range m.small{
        pass,known:=pred(d);if !known{return Map[K,V]{},false}
        if pass!=flipped{kept=append(kept,d)}
    }
    if len(kept)!=len(m.small){m.small=kept}
    return m,true
}
