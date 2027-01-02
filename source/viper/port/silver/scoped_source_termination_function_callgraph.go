// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FunctionCheck.scala306–324, retained actual source graph and SCC lazies.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type sourceFunctionCallGraphOwner struct{
 graph *sourceSCCGraph[*Function,any]; law *sourceSCCJavaKeyLaw[*Function]
 addVertex func(*Function)bool
 addEdge func(*Function,*Function)bool
}
type sourceFunctionGraphFactory struct{
 // Actual source DefaultDirectedGraph(classOf[DefaultEdge]) constructor
 // witness and actual Java HashSet static PRESENT. Neither is native.
 construct func(*sourceSCCJavaKeyLaw[*Function])(*sourceFunctionCallGraphOwner,bool)
 present *sourceSCCJavaPresent
}
func sourceFunctionGraphKeyKnown(f *Function)bool{
 if ScopedSourceGlobalFunctionMarked(f){_,k:=scopedSourceGlobalFunctionFields(f);return k}
 if ScopedSourcePureFunctionMarked(f){_,k:=ScopedSourcePureFunctionFieldsOf(f);return k}
 if ScopedSourceLibraryFunctionMarked(f){_,k:=ScopedSourceLibraryFunctionFieldsOf(f);return k}
 return false
}
func sourceFunctionGraphHash(f *Function)(uint32,bool){
 if !sourceFunctionGraphKeyKnown(f){return 0,false}
 // Actual original retained case class hashCode lazy. Its selected
 // native entry has guarded owner and source product hash; no fallback.
 return uint32(f.HashCode()),true
}
func sourceFunctionGraphSame(a,b *Function)(bool,bool){return a==b,sourceFunctionGraphKeyKnown(a)&&sourceFunctionGraphKeyKnown(b)}
func sourceFunctionGraphEqual(a,b *Function)(bool,bool){
 if !sourceFunctionGraphKeyKnown(a)||!sourceFunctionGraphKeyKnown(b){return false,false}
 if a==b{return true,true}
 if ScopedSourceGlobalFunctionMarked(a)!=ScopedSourceGlobalFunctionMarked(b)||ScopedSourcePureFunctionMarked(a)!=ScopedSourcePureFunctionMarked(b)||ScopedSourceLibraryFunctionMarked(a)!=ScopedSourceLibraryFunctionMarked(b){
    same,k:=SourceCauseStringEqual(a.Name(),b.Name());if !k||!same{return same,k};return false,false
 }
 return sourceTerminationNodeEqual(a,b,make(map[sourceParsedNodePair]bool))
}
func sourceFunctionCheckGraph(b *FunctionCheckBase,factory *sourceFunctionGraphFactory)(*sourceFunctionCallGraphOwner,bool){
 o,k:=sourceFunctionCheckFields(b);if !k||factory==nil||factory.construct==nil{return nil,false}
 if o.graphFactory!=nil&&o.graphFactory!=factory{return nil,false}
 v,k:=b.functionCallGraph_.GetQualified(func()(any,bool){
   // Original new DefaultDirectedGraph first, actual source key law.
   law:=&sourceSCCJavaKeyLaw[*Function]{hash:sourceFunctionGraphHash,same:sourceFunctionGraphSame,equal:sourceFunctionGraphEqual}
   graph,k:=factory.construct(law);if !k||graph==nil||graph.graph==nil||graph.law!=law||graph.addVertex==nil||graph.addEdge==nil{return nil,false}
   p:=o.self.Program()
   fields,k:=ScopedSourceProgramFieldsOf(p);if !k{return nil,false}
   if !sourcewriterlist.Forall(fields.Functions,graph.addVertex){return nil,false}
   fields,k=ScopedSourceProgramFieldsOf(o.self.Program());if !k{return nil,false}
   if !sourcewriterlist.Forall(fields.Functions,func(f *Function)bool{
      es,k:=sourceFunctionAllSubexpressions(f);if !k{return false}
      process:=func(e Exp)bool{return sourceProgramPreorder(e,func(n Node)bool{
        if app,ok:=n.(*FuncApp);ok{
           if _,k:=sourceProgramFunctionAppArgs(app);!k{return false}
           lookup:=app.Func();program:=o.self.Program();if _,k:=ScopedSourceProgramFieldsOf(program);!k{return false}
           callee,k:=lookup(program).(*Function);if !k||!sourceFunctionGraphKeyKnown(callee){return false}
           // Graph.addEdge result ignored in original foreach; bool here is qualification.
           return graph.addEdge(f,callee)
        };return true
      },make(map[Node]bool))}
      if es.list.Known(){return sourcewriterlist.Forall(es.list,process)}
      for i:=0;i<es.vector.Len();i++{if !process(es.vector.At(i)){return false}};return true
   }){return nil,false}
   o.graphFactory=factory;o.graph=graph;return graph,true
 },func(v any)bool{x,k:=v.(*sourceFunctionCallGraphOwner);return k&&x!=nil&&x==o.graph&&o.graphFactory==factory})
 if !k{return nil,false};return v.(*sourceFunctionCallGraphOwner),true
}
func sourceFunctionCheckSCCs(b *FunctionCheckBase,factory *sourceFunctionGraphFactory)(sourcewriterlist.List[scalachamp.Set[*Function]],bool){
 var no sourcewriterlist.List[scalachamp.Set[*Function]]
 o,k:=sourceFunctionCheckFields(b);if !k||factory==nil||factory.present==nil{return no,false}
 if o.graphFactory!=nil&&o.graphFactory!=factory{return no,false}
 v,k:=b.mutuallyRecursiveFunctions_.GetQualified(func()(any,bool){
   graph,k:=sourceFunctionCheckGraph(b,factory);if !k{return nil,false}
   ops,k:=scalachamp.NewOps(sourceFunctionGraphHash,sourceFunctionGraphEqual,sourceFunctionGraphSame);if !k{return nil,false}
   result,k:=sourceSCCMutuallyRecursiveVertices(graph.graph,graph.law,factory.present,ops);if !k{return nil,false}
   o.recursive=result;o.recursiveKnown=true;return result,true
 },func(v any)bool{
   x,k:=v.(sourcewriterlist.List[scalachamp.Set[*Function]]);if !k||!o.recursiveKnown{return false}
   same,k:=sourcewriterlist.Same(x,o.recursive);return k&&same
 })
 if !k{return no,false};return v.(sourcewriterlist.List[scalachamp.Set[*Function]]),true
}
