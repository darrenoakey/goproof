// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationPlugin.scala254–258 selected problematic calls.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationCalledFunction(app *FuncApp,p *Program)(*Function,bool){
 if _,k:=sourceProgramFunctionAppArgs(app);!k{return nil,false}
 if _,k:=ScopedSourceProgramFieldsOf(p);!k{return nil,false}
 // Actual original def func returns a fresh Program=>Function closure.
 lookup:=app.Func()
 f,ok:=lookup(p).(*Function);return f,ok&&sourcePureFunctionNodeOwned(f)
}
func sourceTerminationProblematicLift(n Node,p *Program,f *Function,cycles sourceoption.Option[scalachamp.Set[string]])(sourceoption.Option[*FuncApp],bool){
 no:=sourceoption.None[*FuncApp]()
 fa,ok:=n.(*FuncApp);if !ok{return no,true}
 called,k:=sourceTerminationCalledFunction(fa,p);if !k{return no,false}
 same,k:=sourceProgramScopeNodeEqual(called,f,make(map[sourceParsedNodePair]bool));if !k{return no,false}
 if same{return sourceoption.Some(fa),true}
 // Original separate second case guard only after first false.
 if cycles.IsDefined(){
   member,k:=cycles.Get().Contains(fa.Funcname());if !k{return no,false}
   if member{return sourceoption.Some(fa),true}
 }
 return no,true
}
func sourceTerminationProblematicPosts(p *Program,f *Function,cycles sourceoption.Option[scalachamp.Set[string]])(SourceDomainSeq[*FuncApp],bool){
 var no SourceDomainSeq[*FuncApp]
 fields,k:=sourceFunctionContractFieldsOf(f);if !k||!cycles.Known(){return no,false}
 collect:=func(e Exp)(sourcewriterlist.List[*FuncApp],bool){
    roots:=sourcewriterlist.Literal[Node](e)
    return sourcewriterlist.FlatMapSeq(roots,func(n Node)(sourcewriterlist.List[*FuncApp],sourcewritervec.SourceWriterEffectVector[*FuncApp],bool){
      r,k:=sourceTerminationShallow(n,func(n Node)(sourceoption.Option[*FuncApp],bool){return sourceTerminationProblematicLift(n,p,f,cycles)},make(map[Node]bool))
      return r.list,r.vector,k&&r.known()
    })
 }
 if fields.posts.list.Known(){
    result,k:=sourcewriterlist.FlatMapSeq(fields.posts.list,func(e Exp)(sourcewriterlist.List[*FuncApp],sourcewritervec.SourceWriterEffectVector[*FuncApp],bool){r,k:=collect(e);return r,sourcewritervec.SourceWriterEffectVector[*FuncApp]{},k})
    return SourceDomainSeqList(result),k
 }
 var values []*FuncApp
 for i:=0;i<fields.posts.vector.Len();i++{r,k:=collect(fields.posts.vector.At(i));if !k{return no,false};r.Each(func(fa *FuncApp){values=append(values,fa)})}
 result,k:=sourcewritervec.BuildFrom(fields.posts.vector,values);return SourceDomainSeqVector(result),k
}
