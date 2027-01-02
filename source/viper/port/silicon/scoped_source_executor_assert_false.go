// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala548–561 original assert false actual smoke success and
// disabled exploration; original failure/extended/package held.
package silicon
import("gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/silver")
type sourceExecutorAssertFalseWitness struct{
 self *sourceExecutorAssertFalseWitness
 root *sourceExecutorAssertWitness
 flowModule,magicWandModule,continueDefault,successModule func()bool
 smoke *sourceDeciderSmokeWitness
 retry *sourceWorkerTryOrFailWitness
 infeasible *sourceInfeasiblePathWitness
 analyze func(*Config)(bool,bool)
 failure *sourceExecutorFalseFailureWitness
}
func(w *sourceExecutorAssertFalseWitness)known(x *ExecutorT,v *WorkerVerifierImpl,root *sourceExecutorAssertWitness)bool{
 return w!=nil&&w.self==w&&w.root==root&&root.falseSmoke==w&&root.known(x,v)&&w.flowModule!=nil&&w.magicWandModule!=nil&&w.continueDefault!=nil&&w.successModule!=nil&&w.smoke!=nil&&w.retry.known(v)&&w.infeasible!=nil&&w.analyze!=nil
}
func sourceExecutorAssertFalse(x *ExecutorT,s *State,stmt *silver.Assert,a *silver.FalseLit,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),root *sourceExecutorAssertWitness,w *sourceExecutorAssertFalseWitness)(VerificationResult,bool){
 if !w.known(x,v,root)||!sourceMethodExecutionStateKnown(s)||s.sourceInitialState.isInPackage||q==nil{return nil,false}
 // Original executionFlowController receiver first, then fresh
 // s.copy(h=magicWandSupporter.getEvalHeap(s,v)); nonextended only.
 if !w.flowModule()||!w.magicWandModule(){return nil,false}
 start,k:=sourceExecutorExecutionHeapCopy(s,root.consumer.state);if !k{return nil,false}
 return sourceWorkerTryOrFail0(start,v,func(s1 *State,v1 *WorkerVerifierImpl,qs func(*State,*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
  d,k:=v1.Decider().(*DefaultDeciderT);if !k{return nil,false}
  smoke,k:=sourceDeciderCheckSmoke(d,infos,true,w.smoke);if !k{return nil,false};if !smoke{return sourceExecutorAssertFalseFailure(x,s1,stmt,a,v1,infos,qs,root,w,w.failure)}
  // Original smoke success QS(s1.copy(h=s.h),v1), fresh 49
  // generated defaults and independently retained outer h.
  old,k:=s1.sourceInitialState.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
  next,k:=sourceMethodNestedCopy(s1,old,s.sourceInitialState.heap,102,root.consumer.state);if !k{return nil,false}
  return qs(next,v1)
 },func(s2 *State,v2 *WorkerVerifierImpl)(VerificationResult,bool){
  // Original InfeasiblePath.continueIfExplorationEnabled with by-name
  // Success() and omitted alwaysContinue false. Disabled exploration
  // means stopped Success only; continuation Q remains unforced.
  inf,k:=sourceInfeasiblePathModule(w.infeasible);if !k||!w.continueDefault(){return nil,false}
  skip,k:=sourceInfeasibleSkipPaths(inf,v2,w.infeasible,root.config,w.analyze);if !k||!skip||!w.successModule(){return nil,false}
  return sourceNewSiliconSuccess()
 },w.retry)
}
