// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala990–1065, actual Tarjan source order.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceChopperIntEdges struct{
 self *sourceChopperIntEdges
 array []*sourceChopperTreeSet[int]
}
type sourceChopperComponentOwner[A any]struct{
 self *Component[A]
 nodes sourcewriterlist.List[A]
}
func sourceChopperNewIntComponent(nodes sourcewriterlist.List[int])(*Component[int],bool){
 if !nodes.Known()||nodes.IsEmpty(){return nil,false}
 proxy:=sourcewriterlist.Head(nodes)
 c:=&Component[int]{nodes:nodes.Values(),proxy:proxy}
 c.sourceChopper=&sourceChopperComponentOwner[int]{c,nodes}
 return c,true
}
func sourceChopperIntComponentFields(c *Component[int])(sourcewriterlist.List[int],bool){
 var no sourcewriterlist.List[int]
 if c==nil||c.sourceChopper==nil||c.sourceChopper.self!=c{return no,false}
 nodes:=c.sourceChopper.nodes
 if !nodes.Known()||nodes.IsEmpty()||nodes.Len()!=len(c.nodes)||sourcewriterlist.Head(nodes)!=c.proxy{return no,false}
 i:=0
 matched:=sourcewriterlist.Forall(nodes,func(n int)bool{same:=n==c.nodes[i];i++;return same})
 return nodes,matched
}
func sourceChopperFastComponents(n int,edges *sourceChopperIntEdges)(sourcewritervec.SourceWriterEffectVector[*Component[int]],bool){
 var no sourcewritervec.SourceWriterEffectVector[*Component[int]]
 if n<0||n>1<<20||edges==nil||edges.self!=edges||len(edges.array)!=n{return no,false}
 index:=int32(0)
 stack:=sourceNewParserDeque[int]()
 // Original four independent Array.ofDim allocations.
 visited:=make([]bool,n)
 indices:=make([]int32,n)
 lowLinks:=make([]int32,n)
 onStack:=make([]bool,n)
 components:=sourcewriterlist.Nil[*Component[int]]()
 var strongConnect func(int)bool
 strongConnect=func(currentNode int)bool{
    visited[currentNode]=true
    indices[currentNode]=index
    lowLinks[currentNode]=index
    index++
    if !stack.prepend(currentNode){return false}
    onStack[currentNode]=true
    adjacent:=edges.array[currentNode]
    if !adjacent.known()||adjacent.ordering!=sourceChopperIntOrdering{return false}
    if !adjacent.each(func(successor int)bool{
       if successor<0||successor>=n{return false}
       if !visited[successor]{
          if !strongConnect(successor){return false}
          a,b:=lowLinks[currentNode],lowLinks[successor];if b<a{a=b};lowLinks[currentNode]=a
       }else if onStack[successor]{
          a,b:=lowLinks[currentNode],indices[successor];if b<a{a=b};lowLinks[currentNode]=a
       }
       return true
    }){return false}
    if lowLinks[currentNode]==indices[currentNode]{
       component:=sourcewriterlist.Nil[int]()
       curr:=currentNode
       for{
          var k bool
          curr,k=stack.removeHead();if !k{return false}
          onStack[curr]=false
          component=sourcewriterlist.Cons(curr,component)
          if curr==currentNode{break}
       }
       c,k:=sourceChopperNewIntComponent(component);if !k{return false}
       components=sourcewriterlist.Cons(c,components)
    }
    return true
 }
 // Original Range 0 until N .withFilter(!visited(v)).foreach
 // demand guard at visit time, not materialized filter.
 for v:=0;v<n;v++{if !visited[v]&&!strongConnect(v){return no,false}}
 // Original components.toVector factory traverses actual List in
 // reverse component-completion order. Logical Vector owner only.
 values:=make([]*Component[int],0,components.Len())
 components.Each(func(c *Component[int]){values=append(values,c)})
 return sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*Component[int]](),values)
}
