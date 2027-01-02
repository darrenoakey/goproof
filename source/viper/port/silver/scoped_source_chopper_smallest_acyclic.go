// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala229–290 smallestCutWithoutCycles.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceChopperCutState struct{kind uint8;startId int}
func sourceChopperSmallestAcyclic[A any](n int,nodes sourcewritervec.SourceWriterEffectVector[A],edges []*sourceChopperTreeSet[A],id func(A)(int,bool),same func(A,A)(bool,bool))(sourcewritervec.SourceWriterEffectVector[sourcewriterlist.List[A]],bool){
 var no sourcewritervec.SourceWriterEffectVector[sourcewriterlist.List[A]]
 if n<0||n>1<<20||!nodes.Known()||len(edges)!=n||id==nil||same==nil{return no,false}
 // Original local stable case objects, lazily demanded in the
 // selected Array.fill and state transitions; Finalized fresh per node.
 var notVisited,notFinalized *sourceChopperCutState
 state:=make([]*sourceChopperCutState,n)
 for i:=range state{if notVisited==nil{notVisited=&sourceChopperCutState{kind:1}};state[i]=notVisited}
 notRoot:=make([]bool,n)
 reachableNodes:=make([]*sourceChopperImmutableTreeSet[A],n)
 dfs:=func(start A)bool{
    stack:=sourceNewParserDeque[A]()
    if !stack.append(start){return false}
    startId,k:=id(start);if !k||startId<0||startId>=n{return false}
    for stack.length()!=0{
       node,k:=stack.removeHead();if !k{return false}
       nodeId,k:=id(node);if !k||nodeId<0||nodeId>=n{return false}
       current:=state[nodeId]
       if current==notVisited{
          if notFinalized==nil{notFinalized=&sourceChopperCutState{kind:2}}
          state[nodeId]=notFinalized
          if !stack.prepend(node)||!stack.pushAllTreeSet(edges[nodeId]){return false}
       }else if current==notFinalized{
          state[nodeId]=&sourceChopperCutState{kind:3,startId:startId}
          // Original edges(nodeId).foldLeft(initial SortedSet(node)).
          // Receiver before independent Ordering.by and constructor.
          adjacent:=edges[nodeId];if !adjacent.known(){return false}
          ordering,k:=sourceNewChopperOrdering(func(l,r A)(int,bool){
             a,k:=id(l);if !k{return 0,false};b,k:=id(r);if !k{return 0,false}
             return sourceChopperIntCompare(a,b)
          });if !k{return false}
          result,k:=sourceChopperImmutableSingleton(node,ordering,same);if !k{return false}
          // Original IterableOnceOps.foldLeft non-IndexedSeq uses
          // actual TreeSet.keysIterator (not foreachKey).
          iterator,k:=adjacent.keysIterator();if !k{return false}
          for iterator.hasNext(){
             neighbor,k:=iterator.next();if !k{return false}
             neighborID,k:=id(neighbor);if !k||neighborID<0||neighborID>=n{return false}
             result,k=result.concat(reachableNodes[neighborID]);if !k{return false}
          }
          reachableNodes[nodeId]=result
       }else{
          if current==nil||current.kind!=3{return false}
          if current.startId==startId{continue}
          notRoot[nodeId]=true
       }
    }
    return true
 }
 for i:=0;i<nodes.Len();i++{if !dfs(nodes.At(i)){return no,false}}
 identified,k:=sourcewritervec.Map(nodes,func(node A)(*sourceChopperNodeID[A],bool){
    i,k:=id(node);if !k{return nil,false};return &sourceChopperNodeID[A]{node,i},true
 });if !k{return no,false}
 var out []sourcewriterlist.List[A]
 for i:=0;i<identified.Len();i++{
    pair:=identified.At(i);if pair.id<0||pair.id>=n{return no,false}
    if !notRoot[pair.id]{
       list,k:=reachableNodes[pair.id].toList();if !k{return no,false}
       out=append(out,list)
    }
 }
 return sourcewritervec.BuildFrom(identified,out)
}
