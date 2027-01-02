// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala990–1001,1072–1110.
package silver
import "gobra-direct/viper/deps/sourcewritervec"
// Original SCC.orderingIntComponent is one Ordering.by(_.proxy).
var sourceChopperComponentOrdering=func()*sourceChopperOrdering[*Component[int]]{
 o,_:=sourceNewChopperOrdering(func(l,r *Component[int])(int,bool){
    if _,k:=sourceChopperIntComponentFields(l);!k{return 0,false}
    a:=l.proxy
    if _,k:=sourceChopperIntComponentFields(r);!k{return 0,false}
    b:=r.proxy
    return sourceChopperIntOrdering.compare(a,b)
 });return o
}()
type sourceChopperFastComputeResult struct{
 components sourcewritervec.SourceWriterEffectVector[*Component[int]]
 idToComponent func(int)(*Component[int],bool)
 edges []*sourceChopperTreeSet[*Component[int]]
}
func sourceChopperFastCompute(n int,edges *sourceChopperIntEdges)(*sourceChopperFastComputeResult,bool){
 cs,k:=sourceChopperFastComponents(n,edges);if !k{return nil,false}
 idToComponent:=make([]*Component[int],n)
 // Original Vector.foreach(c) then actual c.nodes.foreach(v).
 for i:=0;i<cs.Len();i++{
    c:=cs.At(i)
    nodes,k:=sourceChopperIntComponentFields(c);if !k{return nil,false}
    known:=true
    nodes.Each(func(v int){if !known{return};if v<0||v>=n{known=false;return};idToComponent[v]=c})
    if !known{return nil,false}
 }
 idToComponentF:=func(i int)(*Component[int],bool){if i<0||i>=len(idToComponent){return nil,false};return idToComponent[i],true}
 // Original Array.fill(N) repeated fresh mutable.SortedSet.empty,
 // not one shared set. Ordering.by is the same original module owner.
 csEdges:=make([]*sourceChopperTreeSet[*Component[int]],n)
 for i:=range csEdges{
    set,k:=sourceNewChopperTreeSet(sourceChopperComponentOrdering);if !k{return nil,false}
    csEdges[i]=set
 }
 for l:=0;l<n;l++{
    set:=edges.array[l]
    if !set.known()||!set.each(func(r int)bool{
       if r<0||r>=n{return false}
       cl:=idToComponent[l];cr:=idToComponent[r]
       if cl!=nil&&cr!=nil&&cl.proxy!=cr.proxy{
          proxy:=cl.proxy
          if proxy<0||proxy>=n{return false}
          _,k:=csEdges[proxy].add(cr);if !k{return false}
       }
       return true
    }){return nil,false}
 }
 return &sourceChopperFastComputeResult{cs,idToComponentF,csEdges},true
}
