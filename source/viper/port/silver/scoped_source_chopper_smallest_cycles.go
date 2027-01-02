// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala300–357 smallestCutWithCycles.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceChopperNodeID[A any]struct{node A;id int}
func sourceChopperSmallestCycles[A any](n int,nodes sourcewritervec.SourceWriterEffectVector[A],edges []*sourceChopperTreeSet[A],id func(A)(int,bool))(sourcewritervec.SourceWriterEffectVector[sourcewriterlist.List[A]],bool){
 var no sourcewritervec.SourceWriterEffectVector[sourcewriterlist.List[A]]
 if n<0||n>1<<20||!nodes.Known()||len(edges)!=n||id==nil{return no,false}
 globalVisited:=make([]bool,n)
 notRoot:=make([]bool,n)
 reachableNodes:=make([]*sourceChopperTreeSet[A],n)
 dfs:=func(start A)bool{
    // Original Stack(start) actual Stack.from(empty ++ singleton).
    stack:=sourceNewParserDeque[A]()
    if !stack.append(start){return false}
    // Original fresh Ordering.by(id) for independent sorted set.
    ordering,k:=sourceNewChopperOrdering(func(l,r A)(int,bool){
       a,k:=id(l);if !k{return 0,false}
       b,k:=id(r);if !k{return 0,false}
       return sourceChopperIntCompare(a,b)
    });if !k{return false}
    result,k:=sourceNewChopperTreeSet(ordering);if !k{return false}
    localVisited:=make([]bool,n)
    for stack.length()!=0{
       node,k:=stack.removeHead();if !k{return false}
       nodeId,k:=id(node);if !k||nodeId<0||nodeId>=n{return false}
       if !localVisited[nodeId]{
          localVisited[nodeId]=true
          if globalVisited[nodeId]{notRoot[nodeId]=true}
          globalVisited[nodeId]=true
          if _,k:=result.add(node);!k{return false}
          if !stack.pushAllTreeSet(edges[nodeId]){return false}
       }
    }
    startId,k:=id(start);if !k||startId<0||startId>=n{return false}
    reachableNodes[startId]=result
    return true
 }
 for i:=0;i<nodes.Len();i++{if !dfs(nodes.At(i)){return no,false}}
 // Original value-definition in for-comprehension first complete
 // strict map to Tuple2(node,nodeId). Subsequent withFilter.map
 // evaluates notRoot and then actual reachableNodes.toList in order.
 identified,k:=sourcewritervec.Map(nodes,func(node A)(*sourceChopperNodeID[A],bool){
    i,k:=id(node);if !k{return nil,false};return &sourceChopperNodeID[A]{node,i},true
 });if !k{return no,false}
 var out []sourcewriterlist.List[A]
 for i:=0;i<identified.Len();i++{
    pair:=identified.At(i);if pair.id<0||pair.id>=n{return no,false}
    if !notRoot[pair.id]{
       set:=reachableNodes[pair.id];if !set.known(){return no,false}
       list,k:=set.toList();if !k{return no,false}
       out=append(out,list)
    }
 }
 return sourcewritervec.BuildFrom(identified,out)
}
