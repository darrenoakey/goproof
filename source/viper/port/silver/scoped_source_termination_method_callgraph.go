// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala264–286, actual retained graph and SCC lazies.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type sourceMethodCallGraphOwner struct{
 graph *sourceSCCGraph[*Method,any];law *sourceSCCJavaKeyLaw[*Method]
 addVertex func(*Method)bool
 addEdge func(*Method,*Method)bool
}
type sourceMethodGraphFactory struct{
 construct func(*sourceSCCJavaKeyLaw[*Method])(*sourceMethodCallGraphOwner,bool)
 present *sourceSCCJavaPresent
}
func sourceMethodGraphKeyKnown(m *Method)bool{
 if ScopedSourceDefaultMethodMarked(m){_,k:=ScopedSourceDefaultMethodFieldsOf(m);return k}
 if ScopedSourceLibraryMethodMarked(m){_,k:=ScopedSourceLibraryMethodFieldsOf(m);return k}
 o,k:=sourceParsedMethodFields(m);return k&&!o.partial
}
func sourceMethodGraphHash(m *Method)(uint32,bool){
 if !sourceMethodGraphKeyKnown(m){return 0,false}
 return uint32(m.HashCode()),true
}
func sourceMethodGraphSame(a,b *Method)(bool,bool){return a==b,sourceMethodGraphKeyKnown(a)&&sourceMethodGraphKeyKnown(b)}
func sourceMethodGraphEqual(a,b *Method)(bool,bool){
 if !sourceMethodGraphKeyKnown(a)||!sourceMethodGraphKeyKnown(b){return false,false}
 if a==b{return true,true}
 if ScopedSourceDefaultMethodMarked(a)!=ScopedSourceDefaultMethodMarked(b)||ScopedSourceLibraryMethodMarked(a)!=ScopedSourceLibraryMethodMarked(b){
    same,k:=SourceCauseStringEqual(a.Name(),b.Name());if !k||!same{return same,k};return false,false
 }
 return sourceTerminationNodeEqual(a,b,make(map[sourceParsedNodePair]bool))
}
func sourceMethodCheckGraph(b *MethodCheckBase,factory *sourceMethodGraphFactory)(*sourceMethodCallGraphOwner,bool){
 o,k:=sourceMethodCheckFields(b);if !k||factory==nil||factory.construct==nil{return nil,false}
 if o.graphFactory!=nil&&o.graphFactory!=factory{return nil,false}
 v,k:=b.methodCallGraph_.GetQualified(func()(any,bool){
    // Actual original graph factory first then independent program getter.
    law:=&sourceSCCJavaKeyLaw[*Method]{hash:sourceMethodGraphHash,same:sourceMethodGraphSame,equal:sourceMethodGraphEqual}
    graph,k:=factory.construct(law);if !k||graph==nil||graph.graph==nil||graph.law!=law||graph.addVertex==nil||graph.addEdge==nil{return nil,false}
    f,k:=ScopedSourceProgramFieldsOf(o.self.Program());if !k{return nil,false}
    if !sourcewriterlist.Forall(f.Methods,graph.addVertex){return nil,false}
    f,k=ScopedSourceProgramFieldsOf(o.self.Program());if !k{return nil,false}
    if !sourcewriterlist.Forall(f.Methods,func(m *Method)bool{
      fields,k:=sourceProgramMethodCallFields(m);if !k{return false}
      if fields.body.IsEmpty(){return true}
      return sourceProgramPreorder(fields.body.Get(),func(n Node)bool{
        if call,k:=n.(*MethodCall);k{
          name:=call.MethodName()
          if _,_,k:=sourceProgramMethodActualFields(call);!k{return false}
          program:=o.self.Program();if _,k:=ScopedSourceProgramFieldsOf(program);!k{return false}
          program.MethodsByName()
          callee:=sourceProgramNameGet(&program.sourceProgram.methodsNames,name)
          if callee.IsEmpty()||!sourceMethodGraphKeyKnown(callee.Get()){return false}
          // Graph.addEdge result ignored; bool qualification only.
          return graph.addEdge(m,callee.Get())
        }
        return true
      },make(map[Node]bool))
    }){return nil,false}
    o.graphFactory=factory;o.graph=graph;return graph,true
 },func(v any)bool{x,k:=v.(*sourceMethodCallGraphOwner);return k&&x!=nil&&x==o.graph&&o.graphFactory==factory})
 if !k{return nil,false};return v.(*sourceMethodCallGraphOwner),true
}
func sourceMethodCheckSCCs(b *MethodCheckBase,factory *sourceMethodGraphFactory)(sourcewriterlist.List[scalachamp.Set[*Method]],bool){
 var no sourcewriterlist.List[scalachamp.Set[*Method]]
 o,k:=sourceMethodCheckFields(b);if !k||factory==nil||factory.present==nil{return no,false}
 if o.graphFactory!=nil&&o.graphFactory!=factory{return no,false}
 v,k:=b.mutuallyRecursiveMethods_.GetQualified(func()(any,bool){
   graph,k:=sourceMethodCheckGraph(b,factory);if !k{return nil,false}
   ops,k:=scalachamp.NewOps(sourceMethodGraphHash,sourceMethodGraphEqual,sourceMethodGraphSame);if !k{return nil,false}
   result,k:=sourceSCCMutuallyRecursiveVertices(graph.graph,graph.law,factory.present,ops);if !k{return nil,false}
   o.recursive=result;o.recursiveKnown=true;return result,true
 },func(v any)bool{
   x,k:=v.(sourcewriterlist.List[scalachamp.Set[*Method]]);if !k||!o.recursiveKnown{return false}
   same,k:=sourcewriterlist.Same(x,o.recursive);return k&&same
 })
 if !k{return no,false};return v.(sourcewriterlist.List[scalachamp.Set[*Method]]),true
}
