// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationPlugin.scala254–270 actual toSet and diagnostics.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTerminationProblematicSet(calls SourceDomainSeq[*FuncApp])(scalachamp.Set[*FuncApp],bool){
 var no scalachamp.Set[*FuncApp]
 if !calls.known(){return no,false}
 ops,k:=scalachamp.NewOps(func(x *FuncApp)(uint32,bool){return ScopedSourceFunctionChildHash(x)},func(a,b *FuncApp)(bool,bool){
   return sourceProgramScopeNodeEqual(a,b,make(map[sourceParsedNodePair]bool))
 },func(a,b *FuncApp)(bool,bool){_,ak:=sourceProgramFunctionAppArgs(a);_,bk:=sourceProgramFunctionAppArgs(b);return a==b,ak&&bk})
 if !k{return no,false}
 builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return no,false}
 if calls.list.Known(){if !sourcewriterlist.Forall(calls.list,builder.Add){return no,false}}else{
   for i:=0;i<calls.vector.Len();i++{if !builder.Add(calls.vector.At(i)){return no,false}}
 }
 return builder.Result(),true
}
func sourceTerminationPostError(x *TerminationPlugin,p *Program,f *Function,fa *FuncApp)bool{
 called,k:=sourceTerminationCalledFunction(fa,p);if !k{return false}
 same,k:=sourceProgramScopeNodeEqual(called,f,make(map[sourceParsedNodePair]bool));if !k{return false}
 var message string
 if same{
   // Original left fa.args getter before complete formalArgs.map(_.localVar)
   actual,k:=sourceProgramFunctionAppArgs(fa);if !k{return false}
   args,k:=sourceProgramFunctionFormalArgs(f);if !k{return false}
   mapped,k:=sourceLibrarySeqMap(args,func(d *LocalVarDecl)(*LocalVar,bool){
     if !sourcePureFunctionNodeOwned(d){return nil,false};v:=d.LocalVar();return v,sourcePureFunctionNodeOwned(v)
   });if !k{return false}
   formal,k:=sourceDomainCovariant[*LocalVar,Exp](mapped);if !k{return false}
   eq,k:=sourceDomainAppSeqEqual(actual,formal,func(a,b Exp)(bool,bool){return sourceProgramScopeNodeEqual(a,b,make(map[sourceParsedNodePair]bool))});if !k{return false}
   if eq{
      message="Function "+f.Name()+" has a self-reference in its postcondition and must be proven to be well-founded. Use \"result\" instead to refer to the result of the function."
   }else{message="Function "+f.Name()+" has a self-reference in its postcondition and must be proven to be well-founded. Add a \"decreases\" clause to prove well-foundedness."}
 }else{
   message="Function "+f.Name()+" has a call to mutually-recursive function "+called.Name()+" in its postcondition and must be proven to be well-founded. Add a \"decreases\" clause to prove well-foundedness."
 }
 err,k:=sourceNewConsistencyError(message,fa.Pos());return k&&sourceTerminationReportConsistency(x,err)
}
func sourceTerminationReportProblematic(x *TerminationPlugin,p *Program,f *Function,calls SourceDomainSeq[*FuncApp])bool{
 set,k:=sourceTerminationProblematicSet(calls);if !k{return false}
 return set.Each(func(fa *FuncApp)bool{return sourceTerminationPostError(x,p,f,fa)})
}
