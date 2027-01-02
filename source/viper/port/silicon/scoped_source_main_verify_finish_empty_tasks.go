// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// DefaultMainVerifier.scala294–366 selected actual empty List method
// and CFG tasks, normal trace/debug false original completion.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")

type sourceMainVerifyFinishWitness struct{
 self *sourceMainVerifyFinishWitness
 main *DefaultMainVerifierImpl
 ide func(*Config)(bool,bool)
 currentConfig func()(*Config,bool)
 debug func(*Config)(bool,bool)
 terminationModule,terminationClass func()bool
 report func(silver.Reporter,silver.Message)bool
}
func(w *sourceMainVerifyFinishWitness)known(m *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.main==m&&w.ide!=nil&&w.currentConfig!=nil&&w.debug!=nil&&w.terminationModule!=nil&&w.terminationClass!=nil&&w.report!=nil}
type sourceMainVerificationFuture struct{} // no value admitted in empty task branch
func sourceMainFinishEmptyTasks(p *sourceMainVerifiedMemberPhases,cfgs sourcewriterlist.List[*silver.SilverCfg],input sourceoption.Option[string],w *sourceMainVerifyFinishWitness)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if p==nil||p.self!=p||p.main==nil||!p.pooledComplete||p.finishStarted||p.methodTasksStarted||!w.known(p.main)||!cfgs.Known()||!input.Known(){return no,false}
 p.methodTasksStarted=true
 f,k:=silver.ScopedSourceProgramFieldsOf(p.preamble.program);if !k||!f.Methods.IsEmpty(){return no,false}
 // Original empty concrete List.filterNot then strict map. No
 // excludeMethod or verification-task closure body invoked.
 filtered:=sourcewriterlist.Nil[*silver.Method]()
 if !filtered.IsEmpty(){return no,false}
 methodFutures:=sourcewriterlist.Nil[*sourceMainVerificationFuture]()
 if !cfgs.IsEmpty(){return no,false}
 cfgFutures:=sourcewriterlist.Nil[*sourceMainVerificationFuture]()
 verificationTaskFutures:=sourcewriterlist.Concat(methodFutures,cfgFutures)
 if !verificationTaskFutures.IsEmpty(){return no,false}
 // Original List.flatMap(_.get()) no actual Future access.
 methodResults:=sourcewriterlist.Nil[VerificationResult]()
 p.methodTasksComplete=true
 return sourceMainFinishMethodResults(p,methodResults,input,w)
}
func sourceMainFinishMethodResults(p *sourceMainVerifiedMemberPhases,methodResults sourcewriterlist.List[VerificationResult],input sourceoption.Option[string],w *sourceMainVerifyFinishWitness)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if p==nil||p.self!=p||p.main==nil||!p.pooledComplete||!p.methodTasksComplete||p.finishStarted||!w.known(p.main)||!methodResults.Known()||!input.Known(){return no,false}
 m:=p.main;p.finishStarted=true
 // Original first independent config.ideModeAdvanced, selected
 // false holds actual execution trace/report branch.
 cfg:=m.sourceMain.config
 ide,k:=w.ide(cfg);if !k||ide{return no,false}
 reporter:=m.Reporter();if !m.sourceMain.w.reporterKnown(reporter){return no,false}
 msg,k:=silver.ScopedSourceVerificationTerminationMessage(w.terminationModule,w.terminationClass);if !k||!w.report(reporter,msg){return no,false}
 // Original independent left-associated immutable List concatenations.
 results:=sourcewriterlist.Concat(p.functionResults,p.predicateResults)
 results=sourcewriterlist.Concat(results,methodResults)
 current,k:=w.currentConfig();if !k||current!=cfg{return no,false}
 debug,k:=w.debug(current);if !k||debug{return no,false}
 // Original concrete DefaultMainVerifier afterVerification is no-op.
 // DependencyAnalysisAware override and positive debugger held.
 if !sourceMainVerifierKnown(&m.DefaultMainVerifierBase){return no,false}
 p.finishComplete=true
 return results,true
}
