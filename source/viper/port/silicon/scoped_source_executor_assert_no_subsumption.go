// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala562–569 original disableSubsumption true assert
// consumes actual selected expression, keeps original state for Q.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceExecutorNoSubsumptionWitness struct{
 self *sourceExecutorNoSubsumptionWitness
 root *sourceExecutorAssertWitness
 successModule func()bool
 combineDefault func(VerificationResult)(bool,bool)
}
func(w *sourceExecutorNoSubsumptionWitness)known(x *ExecutorT,v *WorkerVerifierImpl,root *sourceExecutorAssertWitness)bool{return w!=nil&&w.self==w&&w.root==root&&root.noSubsumption==w&&root.known(x,v)&&w.successModule!=nil&&w.combineDefault!=nil}
func sourceExecutorAssertNoSubsumption(x *ExecutorT,s *State,stmt *silver.Assert,a silver.Exp,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),root *sourceExecutorAssertWitness,w *sourceExecutorNoSubsumptionWitness)(VerificationResult,bool){
 if !w.known(x,v,root)||!sourceMethodExecutionStateKnown(s)||q==nil{return nil,false}
 // Original topLevel size then selected Noop withoutSourceInfos
 // positive before independent actual consumer receiver.
 tlcs,k:=silver.ScopedSourceProducerTopLevelConjuncts(a);if !k{return nil,false}
 analysis:=infos
 if tlcs.Len()>1{analysis,k=infos.WithoutSourceInfos().(*NoopAnalysisInfosT);if !k||analysis!=infos||!sourceNoopAnalysisKnown(analysis,infos.sourceNoop.witness){return nil,false}}
 consumer,k:=sourceConsumerModule(root.positive.module);if !k||!root.failedModule(){return nil,false}
 pve,k:=sourceExecutorAssertPartial(stmt,root);if !k{return nil,false}
 r,k:=sourceWorkerConsumeOneSelected(consumer,s,a,pve,v,analysis,func(_ *State,_ sourceoption.Option[Term],_ *WorkerVerifierImpl)(VerificationResult,bool){
  // Original continuation ignores all consumed arguments and returns
  // independently demanded fresh Success.
  if !w.successModule(){return nil,false};return sourceNewSiliconSuccess()
 },root.consumer,root.positive);if !k{return nil,false}
 if _,k:=sourceSiliconResultFields(r);!k{return nil,false}
 // Original r.combine with by-name Q(original s,original v),
 // omitted alwaysWaitForOther default after captured receiver.
 always,k:=w.combineDefault(r);if !k||always{return nil,false}
 return sourceSiliconResultCombine(r,func()(VerificationResult,bool){return q(s,v)},always)
}
