// Source: Scala 2.13.18 immutable Set.scala and HashSet.scala.
// Upstream copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0
// https://www.apache.org/licenses/LICENSE-2.0
// Immutable Set-only removal and difference, on the separately reviewed nodes.
package scalachamp

// removedNode is immutable BitmapIndexedSetNode.removed and its collision
// counterpart. A child reduced to one element is either escalated if it
// was the only child, or migrated into its parent's payload position.
func removedNode[A any](n *node[A],ops *Ops[A],d item[A],shift uint) (*node[A],bool) {
    if n==nil{return nil,true}
    hash:=improve(d.raw)
    if n.collision {
        contained,ok:=containsNode(n,ops,d,shift)
        if !ok{return nil,false};if !contained{return n,true}
        var kept []item[A]
        for _,old:=range n.data {
            eq,ok:=ops.equal(old.value,d.value);if !ok{return nil,false}
            if !eq{kept=append(kept,old)}
        }
        if len(kept)==1{return singleton(kept[0],0),true}
        // In the source a collision node has at least two distinct entries;
        // removal of one cannot remove all under the equality contract.
        if len(kept)<2{return nil,false}
        return collisionNode(kept,hash),true
    }
    bit:=slot(hash,shift)
    if n.dataMap&bit!=0 {
        i:=index(n.dataMap,bit)
        eq,ok:=ops.equal(n.data[i].value,d.value);if !ok{return nil,false};if !eq{return n,true}
        if len(n.data)==2&&len(n.children)==0 {
            // The singleton's bitmap is re-rooted (the source uses the
            // removal key's shared root prefix when this level isn't root).
            return singleton(n.data[1-i],0),true
        }
        return bitmapNode(n.dataMap^bit,n.nodeMap,removeAt(n.data,i),n.children),true
    }
    if n.nodeMap&bit!=0 {
        i:=index(n.nodeMap,bit);old:=n.children[i]
        next,ok:=removedNode(old,ops,d,shift+5);if !ok{return nil,false};if next==old{return n,true}
        switch nodeSize(next) {
        case 0:return n,true // source's unreachable zero-size child outcome
        case 1:
            if n.size==old.size{return next,true}
            return bitmapNode(n.dataMap|bit,n.nodeMap^bit,insertAt(n.data,index(n.dataMap,bit),next.data[0]),removeAt(n.children,i)),true
        default:
            return bitmapNode(n.dataMap,n.nodeMap,n.data,replaceAt(n.children,i,next)),true
        }
    }
    return n,true
}

func (s Set[A]) Remove(v A) (Set[A],bool) {
    if !s.Valid(){return Set[A]{},false}
    if !s.hashed {
        for i,old:=range s.small {
            eq,ok:=s.ops.equal(v,old);if !ok{return Set[A]{},false}
            if eq{s.small=removeAt(s.small,i);return s,true}
        }
        return s,true
    }
    raw,ok:=s.ops.hash(v);if !ok{return Set[A]{},false}
    next,ok:=removedNode(s.root,s.ops,item[A]{v,raw},0);if !ok{return Set[A]{},false}
    s.root=next;return s,true
}

// diffNode compares the original source nodes at the same prefix depth.
// Unlike user Filter, a stored data key uses the other node's stored hash,
// while a child meeting one right data key uses removedNode. Traversal and
// callback argument direction follow the source branches rather than an
// iterator-based subtraction. A changed subtree is compacted by its parent.
func diffNode[A any](n,other *node[A],ops *Ops[A],shift uint) (*node[A],bool) {
    if n==nil{return nil,true};if other==nil{return n,true}
    if n.collision {
        // The collision source delegates to filterImpl with that.contains.
        var kept []item[A]
        for _,d:=range n.data {
            found,ok:=containsNode(other,ops,d,shift);if !ok{return nil,false}
            if !found{kept=append(kept,d)}
        }
        switch len(kept) {
        case 0:return nil,true
        case 1:return singleton(kept[0],0),true
        default:if len(kept)==n.size{return n,true};return collisionNode(kept,n.collisionHash),true
        }
    }
    // BitmapIndexedSetNode diff HashCollisionSetNode is an impossible
    // same-depth combination for well formed source tries.
    if other.collision{return nil,false}
    if n.size==1 {
        found,ok:=containsNode(other,ops,n.data[0],shift);if !ok{return nil,false}
        if found{return nil,true};return n,true
    }
    var dm,nm uint32
    var data []item[A]
    var children []*node[A]
    for all:=n.dataMap|n.nodeMap;all!=0;all&=all-1 {
        bit:=all&(0-all)
        if n.dataMap&bit!=0 {
            d:=n.data[index(n.dataMap,bit)]
            found,ok:=containsNode(other,ops,d,shift);if !ok{return nil,false}
            if !found{dm|=bit;data=append(data,d)}
        } else {
            old:=n.children[index(n.nodeMap,bit)];next:=old
            if other.dataMap&bit!=0 {
                var ok bool
                next,ok=removedNode(old,ops,other.data[index(other.dataMap,bit)],shift+5);if !ok{return nil,false}
            } else if other.nodeMap&bit!=0 {
                var ok bool
                next,ok=diffNode(old,other.children[index(other.nodeMap,bit)],ops,shift+5);if !ok{return nil,false}
            }
            switch nodeSize(next) {
            case 0:
            case 1:dm|=bit;data=append(data,next.data[0])
            default:nm|=bit;children=append(children,next)
            }
        }
    }
    result:=bitmapNode(dm,nm,data,children)
    if nodeSize(result)==n.size{return n,true}
    return result,true
}

// Diff covers the two known immutable representations. Source HashSet.diff
// invokes the node difference twice on a nonempty result (preserved here);
// its other known immutable operand chooses remove-all versus filter-not by
// knownSize. Compact Set.diff folds survivors into the ordinary Set factory.
func (s Set[A]) Diff(other Set[A]) (Set[A],bool) {
    if !s.Valid()||!other.Valid()||other.ops!=s.ops{return Set[A]{},false}
    if !s.hashed {
        result,_:=Empty(s.ops,SetFactory)
        for _,v:=range s.small {
            found,ok:=other.Contains(v);if !ok{return Set[A]{},false}
            if !found{result,ok=result.Add(v);if !ok{return Set[A]{},false}}
        }
        return result,true
    }
    if s.Len()==0||other.Len()==0{return s,true}
    if other.hashed {
        n,ok:=diffNode(s.root,other.root,s.ops,0);if !ok{return Set[A]{},false}
        if n==nil{s.root=nil;return s,true}
        n,ok=diffNode(s.root,other.root,s.ops,0);if !ok{return Set[A]{},false}
        s.root=n;return s,true
    }
    if other.Len()<=s.Len() {
        // The source's private shallow mutation is represented as persistent
        // updates; stop if a removal empties the set, just as source does.
        for _,v:=range other.small {
            var ok bool
            s,ok=s.Remove(v);if !ok{return Set[A]{},false}
            if s.Len()==0{return s,true}
        }
        return s,true
    }
    return s.Filter(other.Contains,true)
}
