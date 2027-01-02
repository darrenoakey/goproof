// Source: Scala 2.13.18 immutable.TreeSet.scala:216,260-295,
// RedBlackTree.scala:989-1002,1199-1212, StrictOptimizedIterableOps.scala:218-231,
// Iterable.scala:981-989 and immutable/collection StrictOptimizedSetOps.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
//
// Dormant distinct actual TreeSet.filter and inherited filterNot source paths.
package scalasorted

// Source RB.splitLast uses the actual last retained key and joins up
// the right spine without comparisons, preserving source representatives.
func splitLast[A any](t *tree[A]) (*tree[A], A) {
    if t.right==nil{return t.left,t.key}
    next,key:=splitLast(t.right)
    return join(t.left,t.key,next),key
}

func join2[A any](left,right *tree[A]) *tree[A] {
    if left==nil{return right}
    if right==nil{return left}
    remaining,key:=splitLast(left)
    return join(remaining,key,right)
}

// RB.filterEntries's recursive fk calls predicate strictly in-order.
// Keep unchanged exact nodes, otherwise source join or join2; blacken
// only at the outermost result, not inside recursion.
func filterEntries[A any](t *tree[A],pred func(A)(bool,bool))(*tree[A],bool) {
    if t==nil{return nil,true}
    k,left,right:=t.key,t.left,t.right
    l,known:=filterEntries(left,pred)
    if !known{return nil,false}
    keep,known:=pred(k)
    if !known{return nil,false}
    r,known:=filterEntries(right,pred)
    if !known{return nil,false}
    if !keep{return join2(l,r),true}
    if l==left&&r==right{return t,true}
    return join(l,k,r),true
}

// Concrete TreeSet.filter calls RB.filterEntries and newSetOrSelf.
// No comparisons are needed; unchanged trees retain wrapper identity.
func Filter[A any](s Set[A],pred func(A)(bool,bool))(Set[A],bool){
    if !s.Valid()||pred==nil{return Set[A]{},false}
    root,known:=filterEntries(s.root,pred)
    if !known{return Set[A]{},false}
    return s.newSetOrSelf(blacken(root)),true
}

// Concrete TreeSet only overrides filter (not filterNot). The latter
// inherits StrictOptimizedIterableOps.filterNot→filterImpl(true).
// SortedSetFactoryDefaults.newSpecificBuilder uses the original
// ordering. Each retained key is added to the actual mutable
// TreeSetBuilder immediately after its predicate, before the next
// iterator element. Result always creates a fresh TreeSet wrapper,
// even for empty or unchanged input; unlike Filter this source path
// can demand compare and reference identity during builder insertion.
func FilterNot[A any](s Set[A],pred func(A)(bool,bool))(Set[A],bool){
    if !s.Valid()||pred==nil{return Set[A]{},false}
    builder,known:=NewBuilder(s.ops)
    if !known{return Set[A]{},false}
    if !s.Each(func(key A)bool{
        drop,known:=pred(key)
        if !known{return false}
        if drop{return true}
        return builder.Add(key)
    }){return Set[A]{},false}
    return builder.Result()
}
