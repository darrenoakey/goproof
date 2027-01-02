// Source: Scala 2.13.18 immutable HashSet.scala:94-170, 539-600,
// 1437-1708, 1837-1858; collection SetOps.concat and immutable Set.scala.
// Upstream copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0
// https://www.apache.org/licenses/LICENSE-2.0
// Dormant source-only immutable Set concatenation, no active collection use.
package scalachamp

// ConcatReuse reports source Set object reuse; native Set is a value carrier
// and may not be compared as a fabricated source reference.
type ConcatReuse uint8
const (
    ConcatFresh ConcatReuse = iota
    ConcatLeft
    ConcatRight
)

// concatNode follows the immutable HashSet bitmap/collision trie merge.
// Its two passes matter: all same-level data/data comparisons precede any
// recursive node/update operations. Equal data/data entries use the right
// representative ONLY when this level actually produces a changed node;
// otherwise the source returns the exact left node.
func concatNode[A any](left,right *node[A],ops *Ops[A],shift uint) (*node[A],bool) {
    if left==nil{return right,true}
    if right==nil||left==right{return left,true}
    if left.collision||right.collision{
        if !left.collision||!right.collision||left.collisionHash!=right.collisionHash||
            left.data[0].raw!=right.data[0].raw{return nil,false}
        // HashCollisionSetNode.concat scans the original left Vector for
        // every right payload, not an accumulating union. SeqOps.contains
        // uses stored == incoming (unlike SeqOps.indexOf in the builder).
        var result []item[A]
        for _,r:=range right.data{
            found:=false
            for _,l:=range left.data{
                eq,ok:=ops.equal(l.value,r.value);if !ok{return nil,false}
                if eq{found=true;break}
            }
            if !found{
                if result==nil{result=append([]item[A](nil),left.data...)}
                result=append(result,r)
            }
        }
        if result==nil{return left,true}
        return collisionNode(result,left.collisionHash),true
    }
    if right.size==1{
        // Actual bitmap singleton branch, stored original hash.
        if len(right.data)!=1||len(right.children)!=0{return nil,false}
        return updated(left,ops,right.data[0],shift,false)
    }
    // Classify the original node bitmaps, echoing source's first pass.
    var bothNodes,leftDataRightNode,leftNodeRightData uint32
    var leftDataOnly,rightDataOnly,leftNodeOnly,rightNodeOnly uint32
    var migrate,equalData uint32
    all:=left.dataMap|left.nodeMap|right.dataMap|right.nodeMap
    for rest:=all;rest!=0;rest&=rest-1{
        bit:=rest&(0-rest)
        switch {
        case left.dataMap&bit!=0:
            if right.dataMap&bit!=0{
                l:=left.data[index(left.dataMap,bit)]
                r:=right.data[index(right.dataMap,bit)]
                same:=false
                if l.raw==r.raw{
                    var ok bool
                    same,ok=ops.equal(l.value,r.value);if !ok{return nil,false}
                }
                if same{equalData|=bit}else{migrate|=bit}
            }else if right.nodeMap&bit!=0{leftDataRightNode|=bit}else{leftDataOnly|=bit}
        case left.nodeMap&bit!=0:
            if right.dataMap&bit!=0{leftNodeRightData|=bit}else if right.nodeMap&bit!=0{bothNodes|=bit}else{leftNodeOnly|=bit}
        case right.dataMap&bit!=0:rightDataOnly|=bit
        case right.nodeMap&bit!=0:rightNodeOnly|=bit
        }
    }
    dm:=leftDataOnly|rightDataOnly|equalData
    nm:=bothNodes|leftDataRightNode|leftNodeRightData|leftNodeOnly|rightNodeOnly|migrate
    if dm==(leftDataOnly|equalData)&&nm==leftNodeOnly{return left,true}

    // Second pass in the same bit order; separate payload/node slices encode
    // Scala's forward payload and reverse physical child positions.
    changed:=false
    var data []item[A]
    var children []*node[A]
    for rest:=all;rest!=0;rest&=rest-1{
        bit:=rest&(0-rest)
        switch {
        case bothNodes&bit!=0:
            l:=left.children[index(left.nodeMap,bit)]
            r:=right.children[index(right.nodeMap,bit)]
            n,ok:=concatNode(l,r,ops,shift+5);if !ok{return nil,false}
            if n!=l{changed=true}
            children=append(children,n)
        case leftDataRightNode&bit!=0:
            // Source starts with the RIGHT child and inserts left payload;
            // representatives and collision vector order follow that choice.
            l:=left.data[index(left.dataMap,bit)]
            r:=right.children[index(right.nodeMap,bit)]
            n,ok:=updated(r,ops,l,shift+5,false);if !ok{return nil,false}
            changed=true
            children=append(children,n)
        case leftNodeRightData&bit!=0:
            l:=left.children[index(left.nodeMap,bit)]
            r:=right.data[index(right.dataMap,bit)]
            n,ok:=updated(l,ops,r,shift+5,false);if !ok{return nil,false}
            if n!=l{changed=true}
            children=append(children,n)
        case leftDataOnly&bit!=0:
            data=append(data,left.data[index(left.dataMap,bit)])
        case rightDataOnly&bit!=0:
            changed=true
            data=append(data,right.data[index(right.dataMap,bit)])
        case leftNodeOnly&bit!=0:
            children=append(children,left.children[index(left.nodeMap,bit)])
        case rightNodeOnly&bit!=0:
            changed=true
            children=append(children,right.children[index(right.nodeMap,bit)])
        case migrate&bit!=0:
            l:=left.data[index(left.dataMap,bit)]
            r:=right.data[index(right.dataMap,bit)]
            n,ok:=mergeInline(l,r,shift+5);if !ok{return nil,false}
            changed=true
            children=append(children,n)
        case equalData&bit!=0:
            data=append(data,right.data[index(right.dataMap,bit)])
        default:return nil,false
        }
    }
    if !changed{return left,true}
    return bitmapNode(dm,nm,data,children),true
}

// concatShallowUpdate is the source updateWithShallowMutations on a private
// bitmap root after its first persistent change. We encode private mutation
// as fresh persistent nodes, but retain its exact callback/representative
// behavior and one-level shallow mutability bitmap. In particular the
// shallow payload branch does NOT ask reference identity as updated does.
func concatShallowUpdate[A any](n *node[A],ops *Ops[A],d item[A],shift uint,mutable uint32) (*node[A],uint32,bool) {
    if n==nil||n.collision{return nil,0,false}
    bit:=slot(improve(d.raw),shift)
    if n.dataMap&bit!=0{
        i:=index(n.dataMap,bit)
        old:=n.data[i]
        if old.raw==d.raw{
            eq,ok:=ops.equal(old.value,d.value);if !ok{return nil,0,false}
            if eq{return n,mutable,true}
        }
        child,ok:=mergeInline(old,d,shift+5);if !ok{return nil,0,false}
        return bitmapNode(n.dataMap^bit,n.nodeMap|bit,removeAt(n.data,i),insertAt(n.children,index(n.nodeMap,bit),child)),mutable|bit,true
    }
    if n.nodeMap&bit!=0{
        i:=index(n.nodeMap,bit)
        old:=n.children[i]
        var child *node[A]
        var ok bool
        if !old.collision&&mutable&bit!=0{
            // Source calls child shallow update with bitmap 0; its returned
            // descendant bitmap is deliberately not propagated to the parent.
            child,_,ok=concatShallowUpdate(old,ops,d,shift+5,0)
        }else{
            child,ok=updated(old,ops,d,shift+5,false)
            if ok&&child!=old{mutable|=bit}
        }
        if !ok{return nil,0,false}
        if child==old{return n,mutable,true}
        return bitmapNode(n.dataMap,n.nodeMap,n.data,replaceAt(n.children,i,child)),mutable,true
    }
    return bitmapNode(n.dataMap|bit,n.nodeMap,insertAt(n.data,index(n.dataMap,bit),d),n.children),mutable,true
}

// Concat represents immutable Set ++ immutable Set in one actual source
// value-law domain. A different Ops object is not proof that its stored
// hashes or equality/ref callbacks match; reject rather than rebuilding.
// No mutable HashSet, LinkedHashSet or arbitrary IterableOnce is admitted.
func Concat[A any](left,right Set[A]) (Set[A],ConcatReuse,bool) {
    var zero Set[A]
    if !left.Valid()||!right.Valid()||left.ops!=right.ops{return zero,ConcatFresh,false}
    if left.hashed&&right.hashed{
        // Exact HashSet.concat(HashSet) branch (right identity wins if its
        // root is returned, including empty left and shared root).
        if left.root==nil{return right,ConcatRight,true}
        root,ok:=concatNode(left.root,right.root,left.ops,0)
        if !ok{return zero,ConcatFresh,false}
        if root==right.root{return right,ConcatRight,true}
        if root==left.root{return left,ConcatLeft,true}
        return Set[A]{ops:left.ops,hashed:true,root:root},ConcatFresh,true
    }
    if left.hashed{
        // Actual non-HashSet iterator branch. It starts persistent and after
        // the first change follows updateWithShallowMutations, not a fold of
        // repeated immutable incl or HashSetBuilder duplicate replacement.
        current:=left.root
        changed:=false
        var mutable uint32
        if !right.Each(func(v A)bool{
            raw,ok:=left.ops.hash(v);if !ok{return false}
            d:=item[A]{value:v,raw:raw}
            if !changed{
                next,ok:=updated(current,left.ops,d,0,false);if !ok{return false}
                if next!=current{
                    changed=true
                    mutable=slot(improve(raw),0)
                    current=next
                }
                return true
            }
            current,mutable,ok=concatShallowUpdate(current,left.ops,d,0,mutable)
            return ok
        }){return zero,ConcatFresh,false}
        if !changed{return left,ConcatLeft,true}
        return Set[A]{ops:left.ops,hashed:true,root:current},ConcatFresh,true
    }
    if len(left.small)==0{
        // EmptySet inherits SetOps.concat, then Set.from(View.Concat).
        // A view is not one of Set.from's recognized concrete reuse cases.
        if right.Len()==0{return left,ConcatLeft,true}
        builder,ok:=NewBuilder(left.ops,SetFactory);if !ok{return zero,ConcatFresh,false}
        if !right.Each(builder.Add){return zero,ConcatFresh,false}
        return builder.Result(),ConcatFresh,true
    }
    // The explicit optimized Set1-4 branch in collection.SetOps.concat
    // genuinely folds immutable incl for the entire input, even if it
    // promotes partway through. This is the source branch, not an
    // approximation of HashSet.concat(HashSet).
    result:=left
    if !right.Each(func(v A)bool{
        var ok bool
        result,ok=result.Add(v)
        return ok
    }){return zero,ConcatFresh,false}
    if result.Len()==left.Len(){return left,ConcatLeft,true}
    return result,ConcatFresh,true
}
