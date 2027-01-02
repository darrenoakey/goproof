// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala849,1166–1194 toFastGraph.
package silver
import "gobra-direct/viper/deps/scalachamp"
type sourceChopperEdge[A any]struct{self *sourceChopperEdge[A];left,right A}
func sourceNewChopperEdge[A any](l,r A)*sourceChopperEdge[A]{e:=&sourceChopperEdge[A]{left:l,right:r};e.self=e;return e}
type sourceChopperFastGraph[A any]struct{
 count int
 edges *sourceChopperIntEdges
 id func(A)(int,bool)
 reverse func(int)(A,bool)
}
func sourceChopperIntHash(v int)(uint32,bool){return uint32(int32(v)),int(int32(v))==v}
func sourceChopperIntEq(a,b int)(bool,bool){
 if int(int32(a))!=a||int(int32(b))!=b{return false,false};return a==b,true
}
func sourceChopperToFastGraph[A any](nodes SourceDomainSeq[A],edges SourceDomainSeq[*sourceChopperEdge[A]],keys *scalachamp.Ops[A],sameValue func(A,A)(bool,bool))(*sourceChopperFastGraph[A],bool){
 if !nodes.known()||!edges.known()||keys==nil||sameValue==nil{return nil,false}
 counter:=int32(0)
 indices,k:=scalachamp.NewSourceMutableLookupMap[A,int](keys);if !k{return nil,false}
 id:=func(x A)(int,bool){
    // Exact concrete mutable.HashMap.getOrElse: direct findNode
    // before any default; not getOrElseUpdate.
    v,found,k:=indices.Get(x);if !k{return 0,false};if found{return v,true}
    index:=int(counter)
    // Original put returns previous Option, ignored. Then increment.
    if _,k:=indices.Put(x,index);!k{return 0,false}
    counter++
    return index,true
 }
 // Original nodes.foreach(id), result ignored and no intermediate Seq.
 if !sourceLibrarySeqForall(nodes,func(n A)bool{_,k:=id(n);return k}){return nil,false}
 idEdges,k:=sourceLibrarySeqMap(edges,func(e *sourceChopperEdge[A])(*sourceChopperEdge[int],bool){
    if e==nil||e.self!=e{return nil,false}
    l,k:=id(e.left);if !k{return nil,false}
    r,k:=id(e.right);if !k{return nil,false}
    return sourceNewChopperEdge(l,r),true
 });if !k{return nil,false}
 intOps,k:=scalachamp.NewOps(sourceChopperIntHash,sourceChopperIntEq,sourceChopperIntEq);if !k{return nil,false}
 mapOps,k:=scalachamp.NewMapOps(intOps,sameValue);if !k{return nil,false}
 rev,k:=scalachamp.EmptyMap(mapOps,scalachamp.SmallMapFactory);if !k{return nil,false}
 // Original mutable indices.foreach actual fresh pair, then independent
 // (idx -> t) fresh binding pair and immutable rev += via updated.
 if !indices.ForEachPair(func(p *scalachamp.SourceMutableMapPair[A,int])bool{
    t,idx:=p.Key(),p.Value()
    binding:=&struct{key int;value A}{idx,t}
    next,k:=rev.Updated(binding.key,binding.value);if !k{return false};rev=next;return true
 }){return nil,false}
 n:=int(counter);if n<0||n>1<<20{return nil,false}
 fastEdges:=&sourceChopperIntEdges{array:make([]*sourceChopperTreeSet[int],n)};fastEdges.self=fastEdges
 for i:=range fastEdges.array{
    set,k:=sourceNewChopperTreeSet(sourceChopperIntOrdering);if !k{return nil,false};fastEdges.array[i]=set
 }
 if !sourceLibrarySeqForall(idEdges,func(e *sourceChopperEdge[int])bool{
    if e==nil||e.self!=e||e.left<0||e.left>=n{return false}
    _,k:=fastEdges.array[e.left].add(e.right);return k
 }){return nil,false}
 // Original return retains the original mutable id closure, and
 // closes over final immutable reverse map for direct apply.
 reverse:=func(i int)(A,bool){return rev.ApplyQualified(i)}
 return &sourceChopperFastGraph[A]{int(counter),fastEdges,id,reverse},true
}
