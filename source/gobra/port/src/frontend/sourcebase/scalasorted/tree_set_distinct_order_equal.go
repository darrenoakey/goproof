// Source: Scala 2.13.18 immutable.TreeSet.equals, SortedSet.equals,
// Set.equals/subsetOf and RedBlackTree.lookup.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package scalasorted

// Contains is the exact tree lookup, which compares at every visited
// nonnull node; unlike insert, it has no key-reference shortcut.
func (s Set[A]) Contains(key A)(bool,bool){
    if !s.Valid(){return false,false}
    for node:=s.root;node!=nil;{
        cmp,ok:=s.ops.compare(key,node.key)
        if !ok{return false,false}
        if cmp<0{node=node.left}else if cmp>0{node=node.right}else{return true,true}
    }
    return false,true
}

// EqualIndependentOrdering is the actual equals route for independently
// constructed TreeSets of the fresh implicit Ordering.ordered family.
// Same wrapper may take reference equality. Distinct wrappers sharing an
// Ordering would select RB.keysEqual, deliberately not asserted here.
func EqualIndependentOrdering[A any](left,right Set[A])(bool,bool){
    if !left.Valid()||!right.Valid(){return false,false}
    if left.identity==right.identity{return true,true}
    if left.ops==right.ops{return false,false}
    if left.Len()!=right.Len(){return false,true}
    same,known:=true,true
    if !left.Each(func(key A)bool{
        same,known=right.Contains(key)
        return same&&known
    }){return same,known}
    return true,true
}
