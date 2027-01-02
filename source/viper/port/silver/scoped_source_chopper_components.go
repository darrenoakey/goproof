// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala990–1001,1120–1133.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/scalachamp")
func sourceChopperNewComponent[A any](nodes sourcewriterlist.List[A])(*Component[A],bool){
 if !nodes.Known()||nodes.IsEmpty(){return nil,false}
 // Original case-class constructor primary nodes then eager proxy.
 proxy:=sourcewriterlist.Head(nodes)
 c:=&Component[A]{nodes:nodes.Values(),proxy:proxy}
 c.sourceChopper=&sourceChopperComponentOwner[A]{c,nodes}
 return c,true
}
func sourceChopperComponentFields[A any](c *Component[A],same func(A,A)(bool,bool))(sourcewriterlist.List[A],bool){
 var no sourcewriterlist.List[A]
 if c==nil||c.sourceChopper==nil||c.sourceChopper.self!=c||same==nil{return no,false}
 nodes:=c.sourceChopper.nodes
 if !nodes.Known()||nodes.IsEmpty()||nodes.Len()!=len(c.nodes){return no,false}
 if eq,k:=same(sourcewriterlist.Head(nodes),c.proxy);!k||!eq{return no,false}
 i:=0
 if !sourcewriterlist.Forall(nodes,func(n A)bool{
    eq,k:=same(n,c.nodes[i]);i++;return k&&eq
 }){return no,false}
 return nodes,true
}
func sourceChopperComponents[A any](nodes SourceDomainSeq[A],edges SourceDomainSeq[*sourceChopperEdge[A]],keys *scalachamp.Ops[A],sameValue func(A,A)(bool,bool))(sourcewritervec.SourceWriterEffectVector[*Component[A]],bool){
 var no sourcewritervec.SourceWriterEffectVector[*Component[A]]
 graph,k:=sourceChopperToFastGraph(nodes,edges,keys,sameValue);if !k{return no,false}
 result,k:=sourceChopperFastComponents(graph.count,graph.edges);if !k{return no,false}
 // Original complete Vector.map, each callback complete actual
 // List.map reverse.apply before fresh Component constructor.
 return sourcewritervec.Map(result,func(c *Component[int])(*Component[A],bool){
    list,k:=sourceChopperIntComponentFields(c);if !k{return nil,false}
    values,k:=sourcewriterlist.MapQualified(list,graph.reverse);if !k{return nil,false}
    return sourceChopperNewComponent(values)
 })
}
