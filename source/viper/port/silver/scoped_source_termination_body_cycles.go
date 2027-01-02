// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Functions.scala48–69/229–245 optimized single graph for
// TerminationPlugin.scala247 body.toSeq via callback.
package silver
import("gobra-direct/viper/deps/jgrapht";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceFunctionCallgraphViaBody(p *Program)(*jgrapht.DefaultDirectedGraph[string],bool){
 fields,known:=ScopedSourceProgramFieldsOf(p);if !known{return nil,false}
 graph:=jgrapht.NewDefaultDirectedGraph[string]()
 if !sourcewriterlist.Forall(fields.Functions,func(f *Function)bool{graph.AddVertex(f.Name());return true}){return nil,false}
 again,known:=ScopedSourceProgramFieldsOf(p);if !known{return nil,false}
 if !sourcewriterlist.Forall(again.Functions,func(f *Function)bool{
   o,k:=sourceFunctionContractFieldsOf(f);if !k{return false}
   expressions:=sourcewriterlist.Nil[Exp]()
   // Actual Option.toSeq original immutable List singleton or Nil.
   if o.body.IsDefined(){expressions=sourcewriterlist.Literal(o.body.Get())}
   return sourcewriterlist.Forall(expressions,func(e Exp)bool{
      return sourceProgramPreorder(e,func(n Node)bool{
        if call,ok:=n.(*FuncApp);ok{
          if _,k:=sourceProgramFunctionAppArgs(call);!k{return false}
          name:=call.Funcname();from:=f.Name()
          if !graph.ContainsVertex(from)||!graph.ContainsVertex(name){return false}
          graph.AddEdge(from,name)
        }
        return true
      },make(map[Node]bool))
   })
 }){return nil,false}
 return graph,true
}
func sourceFunctionCyclesViaBody(p *Program)(sourceFunctionCycleMap,bool){
 var no sourceFunctionCycleMap
 // Original optimized variant builds one graph before independent
 // function flatMap (not one graph per entry).
 graph,known:=sourceFunctionCallgraphViaBody(p);if !known{return no,false}
 fields,known:=ScopedSourceProgramFieldsOf(p);if !known{return no,false}
 cycles,known:=sourcewriterlist.FlatMapOption(fields.Functions,func(f *Function)sourceoption.Option[*sourceFunctionCycleBinding]{
    opt,k:=sourceFunctionFindCycles(graph,f);if !k{return sourceoption.Option[*sourceFunctionCycleBinding]{}};return opt
 });if !known{return no,false}
 return sourceFunctionCycleMapFrom(cycles)
}
func sourceFunctionCycleMapGet(m sourceFunctionCycleMap,name string)(sourceoption.Option[scalachamp.Set[string]],bool){
 no:=sourceoption.None[scalachamp.Set[string]]()
 if !m.known{return no,false}
 // Actual ListMap.get newest-first and query == stored key.
 for cur:=m.head;cur!=nil;cur=cur.init{
   same,k:=SourceCauseStringEqual(name,cur.name);if !k{return no,false}
   if same{if !cur.cycle.Valid(){return no,false};return sourceoption.Some(cur.cycle),true}
 }
 return no,true
}
