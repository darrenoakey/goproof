// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// DefaultMainVerifier.scala294–340 and excludeMethod471–473 selected
// actual List method tasks (empty CFG List). Actual regex, thread/pool
// and worker verification providers remain mandatory and unbound.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceMainMethodTaskWitness struct{
 self *sourceMainMethodTaskWitness
 main *DefaultMainVerifierImpl
 members *sourceMainMemberVerificationEffects
 state *sourceMethodQueuedStateWitness
 pool *sourceWorkerPoolQueueWitness
 include,exclude func(*Config)(string,bool)
 // Actual original java.lang.String.matches on the original String
 // receiver and pattern; no Go regex substitution.
 matches func(string,string)(bool,bool)
 verify func(*DefaultMethodSupporterT,*State,*silver.Method)(sourcewriterlist.List[VerificationResult],bool)
 selected func(*DefaultMethodSupporterT)(*sourceMethodVerifyCompositionWitness,bool)
}
func(w *sourceMainMethodTaskWitness)known(m *DefaultMainVerifierImpl,p *silver.Program)bool{
 return w!=nil&&w.self==w&&w.main==m&&w.members.known(m,p)&&w.state.known(m)&&w.pool!=nil&&w.pool.self==w.pool&&w.pool.pool!=nil&&w.pool.pool.sourcePool!=nil&&w.pool.pool.sourcePool.main==m&&w.include!=nil&&w.exclude!=nil&&w.matches!=nil&&((w.verify!=nil&&w.selected==nil)||(w.verify==nil&&w.selected!=nil))
}
func sourceMainExcludeMethod(m *DefaultMainVerifierImpl,method *silver.Method,w *sourceMainMethodTaskWitness)(bool,bool){
 if !silver.ScopedSourceSiliconInitialStateMemberKnown(method){return false,false}
 // Original independent method.name before each actual config option.
 name:=method.Name();cfg:=m.sourceMain.config
 pattern,k:=w.include(cfg);if !k{return false,false}
 matches,k:=w.matches(name,pattern);if !k{return false,false}
 if !matches{return true,true}
 name=method.Name();pattern,k=w.exclude(m.sourceMain.config);if !k{return false,false}
 return w.matches(name,pattern)
}
func sourceMainMethodTaskResults(p *sourceMainVerifiedMemberPhases,cfgs sourcewriterlist.List[*silver.SilverCfg],w *sourceMainMethodTaskWitness)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if p==nil||p.self!=p||p.main==nil||!p.pooledComplete||p.methodTasksStarted||!cfgs.Known()||!w.known(p.main,p.preamble.program){return no,false}
 p.methodTasksStarted=true
 m:=p.main;program:=p.preamble.program
 f,k:=silver.ScopedSourceProgramFieldsOf(program);if !k{return no,false}
 // Complete actual List.filterNot before any State/task callback.
 methods,k:=sourcewriterlist.FilterQualified(f.Methods,func(method *silver.Method)(bool,bool){exclude,k:=sourceMainExcludeMethod(m,method,w);return !exclude,k});if !k{return no,false}
 futures,k:=sourcewriterlist.MapQualified(methods,func(method *silver.Method)(*sourceWorkerPoolFuture,bool){
  initial,k:=sourceMainCreateInitialState(m,method,program,p.preamble.data,w.members.initial);if !k{return nil,false}
  state,k:=sourceMethodQueuedStateCopy(m,initial,method,w.state);if !k{return nil,false}
  manager,k:=m.VerificationPoolManager_().(*DefaultVerificationPoolManager);if !k||manager!=w.pool.pool{return nil,false}
  // Original deferred task after queue receiver, concrete main
  // verifyMember hook invokes supplied function on unchanged worker.
  return sourceWorkerPoolQueue(manager,func(worker *WorkerVerifierImpl)(sourcewriterlist.List[VerificationResult],bool){
   start,k:=w.members.currentMillis();if !k{return no,false}
   supporter,k:=worker.MethodSupporter().(*DefaultMethodSupporterT);if !k||!sourceMethodSupporterKnown(supporter)||supporter.verifier!=worker{return no,false}
   var raw sourcewriterlist.List[VerificationResult]
   if w.selected!=nil{actual,k:=w.selected(supporter);if !k{return no,false};raw,k=sourceMethodVerifySelected(supporter,state,method,actual);if !k{return no,false}}else{raw,k=w.verify(supporter,state,method);if !k{return no,false}}
   results,k:=sourcewriterlist.FlatMapListIteratorQualified(raw,sourceSiliconExtractAllVerificationResults);if !k{return no,false}
   end,k:=w.members.currentMillis();if !k{return no,false}
   return sourceMainReportMember(m,method,"method",end-start,results,w.members)
  },w.pool)
 });if !k{return no,false}
 // Independent actual CFG List.map selected empty, no CFG task.
 if !cfgs.IsEmpty(){return no,false}
 all:=sourcewriterlist.Concat(futures,sourcewriterlist.Nil[*sourceWorkerPoolFuture]())
 // Original complete list of submitted futures before actual
 // independent flatMap(_.get()) in source order.
 methodsResult,k:=sourcewriterlist.FlatMapListIteratorQualified(all,func(f *sourceWorkerPoolFuture)(sourcewriterlist.List[VerificationResult],bool){return f.get()});if !k{return no,false}
 p.methodTasksComplete=true;return methodsResult,true
}
