// Source: Scala 2.13.18 collection.Map.scala:346-354,
// immutable.Map.scala:210-236,252-255,661-711, and immutable.HashMap.scala:
// 147-153,164-252,748-861,913-938,1350-1619,1865-1873,1907-1926,
// 2005-2027. Copyright EPFL and Lightbend, Inc. dba Akka; Apache 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
// Dormant exact immutable Map concatenation; no active caller.
package scalachamp

// Source MapNode.updated(...,replaceValue=false), used by the
// left-data/right-node concat arm. Duplicate equality retains the actual
// right binding, without asking either key or value reference identity.
func mapConcatKeepExisting[K,V any](n *mapNode[K,V],ops *MapOps[K,V],d mapItem[K,V],shift uint)(*mapNode[K,V],bool){
    if n==nil{return mapSingleton(d,shift),true}
    h:=improve(d.raw)
    if n.collision{
        if n.collisionHash!=h||n.data[0].raw!=d.raw{return nil,false}
        i,ok:=mapCollisionIndex(n,ops,d.entry.Key);if !ok{return nil,false}
        if i>=0{return n,true}
        return mapCollision(insertAt(n.data,len(n.data),d),h),true
    }
    bit:=slot(h,shift)
    if n.dataMap&bit!=0{
        i:=index(n.dataMap,bit);old:=n.data[i]
        if old.raw==d.raw{
            equal,known:=ops.keys.equal(old.entry.Key,d.entry.Key);if !known{return nil,false}
            if equal{return n,true}
        }
        child,ok:=mapMerge(old,d,shift+5);if !ok{return nil,false}
        return mapBitmap(n.dataMap^bit,n.nodeMap|bit,removeAt(n.data,i),insertAt(n.children,index(n.nodeMap,bit),child)),true
    }
    if n.nodeMap&bit!=0{
        i:=index(n.nodeMap,bit);old:=n.children[i]
        child,ok:=mapConcatKeepExisting(old,ops,d,shift+5);if !ok{return nil,false}
        if child==old{return n,true}
        return mapBitmap(n.dataMap,n.nodeMap,n.data,replaceAt(n.children,i,child)),true
    }
    return mapBitmap(n.dataMap|bit,n.nodeMap,insertAt(n.data,index(n.dataMap,bit),d),n.children),true
}

// HashMap BitmapIndexedMapNode.concat tracks changes relative to RIGHT,
// unlike the existing HashSet.concat. All same-level data/data equality
// classification precedes recursive child updates in source bit order.
// Collision leaves retain the actual RIGHT vector and append absent left
// bindings in original left order, looking up each against original right.
func mapConcatNodes[K,V any](left,right *mapNode[K,V],ops *MapOps[K,V],shift uint)(*mapNode[K,V],bool){
    if left==nil{return right,true}
    if right==nil||left==right{return left,true}
    if left.collision||right.collision{
        if !left.collision||!right.collision||left.collisionHash!=right.collisionHash||left.data[0].raw!=right.data[0].raw{return nil,false}
        var result []mapItem[K,V]
        for _,l:=range left.data{
            i,ok:=mapCollisionIndex(right,ops,l.entry.Key);if !ok{return nil,false}
            if i<0{
                if result==nil{result=append([]mapItem[K,V](nil),right.data...)}
                result=append(result,l)
            }
        }
        if result==nil{return right,true}
        return mapCollision(result,left.collisionHash),true
    }
    if right.size==1{
        // Source singleton fast path uses left immutable updated and
        // original stored hash. Key=value reference shortcuts remain.
        if len(right.data)!=1||len(right.children)!=0{return nil,false}
        return mapUpdated(left,ops,right.data[0],shift,false)
    }
    var bothNodes,leftDataRightNode,leftNodeRightData uint32
    var leftDataOnly,rightDataOnly,leftNodeOnly,rightNodeOnly uint32
    var migrate,overwrite,migrationTargets uint32
    all:=left.dataMap|left.nodeMap|right.dataMap|right.nodeMap
    for rest:=all;rest!=0;rest&=rest-1{
        bit:=rest&(0-rest)
        switch{
        case left.dataMap&bit!=0:
            if right.dataMap&bit!=0{
                l:=left.data[index(left.dataMap,bit)]
                r:=right.data[index(right.dataMap,bit)]
                equal:=false
                if l.raw==r.raw{
                    var known bool
                    equal,known=ops.keys.equal(l.entry.Key,r.entry.Key);if !known{return nil,false}
                }
                if equal{overwrite|=bit}else{
                    migrate|=bit
                    migrationTargets|=slot(improve(l.raw),shift)
                }
            }else if right.nodeMap&bit!=0{leftDataRightNode|=bit}else{leftDataOnly|=bit}
        case left.nodeMap&bit!=0:
            if right.dataMap&bit!=0{leftNodeRightData|=bit}else if right.nodeMap&bit!=0{bothNodes|=bit}else{leftNodeOnly|=bit}
        case right.dataMap&bit!=0:rightDataOnly|=bit
        case right.nodeMap&bit!=0:rightNodeOnly|=bit
        }
    }
    dm:=leftDataOnly|rightDataOnly|overwrite
    nm:=bothNodes|leftDataRightNode|leftNodeRightData|leftNodeOnly|rightNodeOnly|migrationTargets
    if dm==(rightDataOnly|overwrite)&&nm==rightNodeOnly{return right,true}
    changed:=false
    var data []mapItem[K,V]
    var children []*mapNode[K,V]
    for rest:=all;rest!=0;rest&=rest-1{
        bit:=rest&(0-rest)
        switch{
        case bothNodes&bit!=0:
            l:=left.children[index(left.nodeMap,bit)]
            r:=right.children[index(right.nodeMap,bit)]
            n,ok:=mapConcatNodes(l,r,ops,shift+5);if !ok{return nil,false}
            if n!=r{changed=true}
            children=append(children,n)
        case leftDataRightNode&bit!=0:
            l:=left.data[index(left.dataMap,bit)]
            r:=right.children[index(right.nodeMap,bit)]
            n,ok:=mapConcatKeepExisting(r,ops,l,shift+5);if !ok{return nil,false}
            if n!=r{changed=true}
            children=append(children,n)
        case leftNodeRightData&bit!=0:
            // Source unconditionally marks changed relative to right,
            // even if ordinary updated returns the LEFT child unchanged.
            changed=true
            l:=left.children[index(left.nodeMap,bit)]
            r:=right.data[index(right.dataMap,bit)]
            n,ok:=mapUpdated(l,ops,r,shift+5,false);if !ok{return nil,false}
            children=append(children,n)
        case leftDataOnly&bit!=0:
            changed=true
            data=append(data,left.data[index(left.dataMap,bit)])
        case rightDataOnly&bit!=0:
            data=append(data,right.data[index(right.dataMap,bit)])
        case leftNodeOnly&bit!=0:
            changed=true
            children=append(children,left.children[index(left.nodeMap,bit)])
        case rightNodeOnly&bit!=0:
            children=append(children,right.children[index(right.nodeMap,bit)])
        case migrate&bit!=0:
            changed=true
            l:=left.data[index(left.dataMap,bit)]
            r:=right.data[index(right.dataMap,bit)]
            n,ok:=mapMerge(l,r,shift+5);if !ok{return nil,false}
            children=append(children,n)
        case overwrite&bit!=0:
            // Both the actual key and value representative come from right.
            data=append(data,right.data[index(right.dataMap,bit)])
        default:return nil,false
        }
    }
    if !changed{return right,true}
    return mapBitmap(dm,nm,data,children),true
}

// Bitmap updateWithShallowMutations writes a private result root (and
// at most an already-private immediate bitmap child). Represent that
// mutation by fresh persistent native nodes; no source-shared node is
// mutated. Preserve the actual callback and representative law, and the
// exact per-call shallow bitmap (descendant returned bitmap discarded).
func mapConcatShallowUpdate[K,V any](n *mapNode[K,V],ops *MapOps[K,V],d mapItem[K,V],shift uint,mutable uint32)(*mapNode[K,V],uint32,bool){
    if n==nil||n.collision{return nil,0,false}
    bit:=slot(improve(d.raw),shift)
    if n.dataMap&bit!=0{
        i:=index(n.dataMap,bit);old:=n.data[i]
        if old.raw==d.raw{
            equal,known:=ops.keys.equal(old.entry.Key,d.entry.Key);if !known{return nil,0,false}
            if equal{
                same,known:=ops.keys.same(old.entry.Key,d.entry.Key);if !known{return nil,0,false}
                if same{
                    same,known=ops.sameValue(old.entry.Value,d.entry.Value);if !known{return nil,0,false}
                    if same{return n,mutable,true}
                }
                old.entry.Value=d.entry.Value
                return mapBitmap(n.dataMap,n.nodeMap,replaceAt(n.data,i,old),n.children),mutable,true
            }
        }
        child,ok:=mapMerge(old,d,shift+5);if !ok{return nil,0,false}
        return mapBitmap(n.dataMap^bit,n.nodeMap|bit,removeAt(n.data,i),insertAt(n.children,index(n.nodeMap,bit),child)),mutable|bit,true
    }
    if n.nodeMap&bit!=0{
        i:=index(n.nodeMap,bit);old:=n.children[i]
        var child *mapNode[K,V]
        var ok bool
        if !old.collision&&mutable&bit!=0{
            child,_,ok=mapConcatShallowUpdate(old,ops,d,shift+5,0)
        }else{
            child,ok=mapUpdated(old,ops,d,shift+5,false)
            if ok&&child!=old{mutable|=bit}
        }
        if !ok{return nil,0,false}
        if child==old{return n,mutable,true}
        return mapBitmap(n.dataMap,n.nodeMap,n.data,replaceAt(n.children,i,child)),mutable,true
    }
    return mapBitmap(n.dataMap|bit,n.nodeMap,insertAt(n.data,index(n.dataMap,bit),d),n.children),mutable,true
}

// MapConcat admits the two actual immutable operands of the same source
// law domain. A distinct native Ops pointer alone cannot prove identical
// retained raw hashes, key equality/identity and value identity. The
// actual source callers should allocate their shared typed law once; no
// arbitrary callback equality or old map rebuild is used to infer it.
// The reuse enum describes source Map identity, not Go value comparison.
func MapConcat[K,V any](left,right Map[K,V])(Map[K,V],ConcatReuse,bool){
    if !left.Valid()||!right.Valid()||left.ops!=right.ops{return Map[K,V]{},ConcatFresh,false}
    return mapConcatSameLaw(left,right)
}

// The common-law implementation is private so future cross-operations
// callers cannot assert equivalence with an unreviewed generic flag.
// Only the exact same-ops entry is currently exposed.
func mapConcatSameLaw[K,V any](left,right Map[K,V])(Map[K,V],ConcatReuse,bool){
    var zero Map[K,V]
    if left.hashed&&right.hashed{
        if left.root==nil{return right,ConcatRight,true}
        root,ok:=mapConcatNodes(left.root,right.root,left.ops,0)
        if !ok{return zero,ConcatFresh,false}
        if root==right.root{return right,ConcatRight,true}
        if root==left.root{return left,ConcatLeft,true}
        return Map[K,V]{ops:left.ops,hashed:true,root:root},ConcatFresh,true
    }
    if left.hashed{
        // HashMap.concat(other immutable Map1-4/EmptyMap): foreachEntry
        // in compact order, fresh key hash, then persistent update until
        // the first actual root change, then private shallow updates.
        current:=left.root
        changed:=false
        var mutable uint32
        if !right.Each(func(entry MapEntry[K,V])bool{
            raw,ok:=left.ops.keys.hash(entry.Key);if !ok{return false}
            item:=mapItem[K,V]{entry:entry,raw:raw}
            if !changed{
                next,ok:=mapUpdated(current,left.ops,item,0,false);if !ok{return false}
                if next!=current{changed=true;mutable=slot(improve(raw),0);current=next}
                return true
            }
            current,mutable,ok=mapConcatShallowUpdate(current,left.ops,item,0,mutable)
            return ok
        }){return zero,ConcatFresh,false}
        if !changed{return left,ConcatLeft,true}
        return Map[K,V]{ops:left.ops,hashed:true,root:current},ConcatFresh,true
    }
    if len(left.small)==0{
        // EmptyMap's concrete immutable-Map suffix override returns the
        // actual right wrapper, including a hash-factory empty Map.
        return right,ConcatRight,true
    }
    // Actual Map1-4 do NOT mix in immutable.StrictOptimizedMapOps.
    // Their inherited collection.MapOps.concat builds Map.from(View.Concat
    // (left,right)). The view is not a recognized immutable Map instance;
    // MapBuilder starts compact and adds both iterators entry-by-entry,
    // recomputing hashes only when actual promotion or insertion demands.
    // Do not use AddMap's direct HashMap hash-preserving optimization.
    builder,ok:=NewMapBuilder(left.ops,SmallMapFactory)
    if !ok{return zero,ConcatFresh,false}
    if !left.Each(func(entry MapEntry[K,V])bool{return builder.Add(entry.Key,entry.Value)})||
       !right.Each(func(entry MapEntry[K,V])bool{return builder.Add(entry.Key,entry.Value)}){return zero,ConcatFresh,false}
    return builder.Result(),ConcatFresh,true
}
