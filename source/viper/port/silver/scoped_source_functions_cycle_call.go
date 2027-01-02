// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Functions.scala25/48–69/190–245 selected List and actual
// rooted Java graph calls, ListMap.from(result) builder/iterator.
package silver
import(
 "strings"
 "gobra-direct/viper/deps/jgrapht"
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
type sourceFunctionSingleIterable struct{value Exp}
type sourceFunctionContractFields struct{pres,posts SourceDomainSeq[Exp];body sourceoption.Option[Exp]}
func sourceFunctionContractFieldsOf(f *Function)(sourceFunctionContractFields,bool){
 if f!=nil&&f.sourcePIMixedFunction!=nil{o,k:=sourcePIMixedFunctionFields(f);if !k{return sourceFunctionContractFields{},false};return sourceFunctionContractFields{SourceDomainSeqList(o.pres),SourceDomainSeqList(o.posts),o.body},true}
 if ScopedSourceGlobalFunctionMarked(f){o,k:=scopedSourceGlobalFunctionFields(f);if !k{return sourceFunctionContractFields{},false};return sourceFunctionContractFields{SourceDomainSeqList(o.pres),SourceDomainSeqList(o.posts),o.body},true}
 if ScopedSourcePureFunctionMarked(f){o,k:=ScopedSourcePureFunctionFieldsOf(f);return sourceFunctionContractFields{SourceDomainSeqVector(o.Pres),SourceDomainSeqVector(o.Posts),o.Body},k}
 o,k:=ScopedSourceLibraryFunctionFieldsOf(f);return sourceFunctionContractFields{SourceDomainSeqList(o.Pres),SourceDomainSeqList(o.Posts),o.Body},k
}
// Actual retained Function body Option; no reconstruction from raw projection.
func ScopedSourceSiliconFunctionBody(f *Function)(sourceoption.Option[Exp],bool){
    fields,k:=sourceFunctionContractFieldsOf(f);return fields.body,k&&fields.body.Known()
}
func sourceFunctionAllSubexpressions(f *Function)(SourceDomainSeq[Exp],bool){
 var no SourceDomainSeq[Exp]
 fields,known:=sourceFunctionContractFieldsOf(f);if !known{return no,false}
 result,known:=sourceDomainConcat(fields.pres,fields.posts);if !known{return no,false}
 // Original Option implicit to Iterable: None is canonical Nil;
 // Some is a fresh non-List Iterable.single.
 if fields.body.IsEmpty(){return sourceDomainConcat(result,SourceDomainSeqList(sourcewriterlist.Nil[Exp]()))}
 single:=&sourceFunctionSingleIterable{fields.body.Get()}
 if result.list.Known(){return SourceDomainSeqList(sourcewriterlist.AppendOne(result.list,single.value)),true}
 v,known:=sourcewritervec.BuildFrom(result.vector,append(result.vector.Values(),single.value));return SourceDomainSeqVector(v),known
}
func sourceFunctionCallgraph(p *Program,entry *Function)(*jgrapht.DefaultDirectedGraph[string],bool){
 fields,known:=ScopedSourceProgramFieldsOf(p);if !known{return nil,false}
 graph:=jgrapht.NewDefaultDirectedGraph[string]()
 if !sourcewriterlist.Forall(fields.Functions,func(f *Function)bool{graph.AddVertex(f.Name());return true}){return nil,false}
 again,known:=ScopedSourceProgramFieldsOf(p);if !known{return nil,false}
 process:=func(f *Function,e Exp)bool{
    return sourceProgramPreorder(e,func(n Node)bool{
        if call,ok:=n.(*FuncApp);ok{
            if _,known:=sourceProgramFunctionAppArgs(call);!known{return false}
            name:=call.Funcname()
            from:=f.Name()
            if !graph.ContainsVertex(from)||!graph.ContainsVertex(name){return false}
            graph.AddEdge(from,name)
        }
        return true
    },make(map[Node]bool))
 }
 if !sourcewriterlist.Forall(again.Functions,func(f *Function)bool{
    same,known:=sourceProgramScopeNodeEqual(f,entry,make(map[sourceParsedNodePair]bool));if !known{return false}
    var expressions SourceDomainSeq[Exp]
    if same{
        fields,known:=sourceFunctionContractFieldsOf(f);if !known{return false};expressions=fields.pres
    }else{expressions,known=sourceFunctionAllSubexpressions(f);if !known{return false}}
    if !expressions.known(){return false}
    if expressions.list.Known(){return sourcewriterlist.Forall(expressions.list,func(e Exp)bool{return process(f,e)})}
    for i:=0;i<expressions.vector.Len();i++{if !process(f,expressions.vector.At(i)){return false}}
    return true
 }){return nil,false}
 return graph,true
}
type sourceFunctionCycleBinding struct{name string;cycle scalachamp.Set[string]}
type sourceFunctionRootedCycleDetector struct{graph *jgrapht.DefaultDirectedGraph[string]}
type sourceJavaCycleSetView struct{actual *jgrapht.SourceRootedCycleSet}
func sourceFunctionFindCycles(graph *jgrapht.DefaultDirectedGraph[string],f *Function)(sourceoption.Option[*sourceFunctionCycleBinding],bool){
 no:=sourceoption.None[*sourceFunctionCycleBinding]()
 detector:=&sourceFunctionRootedCycleDetector{graph}
 cycle,known:=jgrapht.SourceFindRootedCycles(detector.graph,f.Name());if !known{return no,false}
 // Original Java Set.asScala wrapper is the actual insertion-order
 // receiver. Its physical adapter backing remains held.
 view:=&sourceJavaCycleSetView{cycle}
 if view.actual.IsEmpty(){return no,true}
 name:=f.Name()
 ops,known:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,false});if !known{return no,false}
 set,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{return no,false}
 if !view.actual.Each(set.Add){return no,false}
 return sourceoption.Some(&sourceFunctionCycleBinding{name,set.Result()}),true
}
// Original ListMap.from actual input List and unaliased private
// ListMapBuilder stored-key-first traversal. Reverse node links retain
// first insertion position for duplicate keys.
type sourceFunctionCycleMapNode struct{name string;cycle scalachamp.Set[string];init *sourceFunctionCycleMapNode}
type sourceFunctionCycleMap struct{known bool;head *sourceFunctionCycleMapNode}
func sourceFunctionCycleMapFrom(list sourcewriterlist.List[*sourceFunctionCycleBinding])(sourceFunctionCycleMap,bool){
 var no sourceFunctionCycleMap
 if !list.Known(){return no,false}
 var underlying *sourceFunctionCycleMapNode
 if !sourcewriterlist.Forall(list,func(v *sourceFunctionCycleBinding)bool{
    if v==nil||!v.cycle.Valid(){return false}
    for n:=underlying;n!=nil;n=n.init{
        same,known:=SourceCauseStringEqual(n.name,v.name);if !known{return false}
        if same{n.cycle=v.cycle;return true}
    }
    underlying=&sourceFunctionCycleMapNode{v.name,v.cycle,underlying};return true
 }){return no,false}
 return sourceFunctionCycleMap{true,underlying},true
}
func sourceFunctionCycleMapIterator(m sourceFunctionCycleMap)(sourcewriterlist.List[*sourceFunctionCycleBinding],bool){
 var no sourcewriterlist.List[*sourceFunctionCycleBinding]
 if !m.known{return no,false}
 result:=sourcewriterlist.Nil[*sourceFunctionCycleBinding]()
 // Original ListMap.iterator reverse traversal builds fresh tuple
 // plus source Cons in original insertion order before callbacks.
 for n:=m.head;n!=nil;n=n.init{result=sourcewriterlist.Cons(&sourceFunctionCycleBinding{n.name,n.cycle},result)}
 return result,true
}
func sourceFunctionCyclesViaPreconditions(p *Program)(sourceFunctionCycleMap,bool){
 var no sourceFunctionCycleMap
 fields,known:=ScopedSourceProgramFieldsOf(p);if !known{return no,false}
 cycles,known:=sourcewriterlist.FlatMapOption(fields.Functions,func(f *Function)sourceoption.Option[*sourceFunctionCycleBinding]{
    graph,known:=sourceFunctionCallgraph(p,f)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Functions callgraph"})}
    cycle,known:=sourceFunctionFindCycles(graph,f);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Functions rooted cycle"})}
    return cycle
 })
 if !known{return no,false}
 return sourceFunctionCycleMapFrom(cycles)
}
func sourceNoFunctionRecursesViaPreconditions(p *Program)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 s:=sourcewriterlist.Nil[*ConsistencyError]()
 cycles,known:=sourceFunctionCyclesViaPreconditions(p);if !known{return no,false}
 iterator,known:=sourceFunctionCycleMapIterator(cycles);if !known{return no,false}
 if !sourcewriterlist.Forall(iterator,func(v *sourceFunctionCycleBinding)bool{
    msg:="Function "+v.name+" recurses via its precondition"
    if v.cycle.Len()!=0{
        var text strings.Builder
        first:=true
        if !v.cycle.Each(func(name string)bool{if !first{text.WriteString(", ")};first=false;text.WriteString(name);return true}){return false}
        msg+=": the cycle contains the function(s) "+text.String()
    }
    // Original findFunction(name).pos after message, source map lookup.
    def:=p.FindFunction(v.name)
    s=sourcewriterlist.AppendOne(s,NewConsistencyError(msg,def.Pos()))
    return true
 }){return no,false}
 return s,true
}
