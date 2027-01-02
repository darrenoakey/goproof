// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala548–594 actual selected ordinary Assert, not FalseLit,
// disableSubsumption=false, debug=false and no extended exhale.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceExecutorAssertWitness struct{
 self *sourceExecutorAssertWitness
 executor *sourceExecutorModuleWitness
 config func()(*Config,bool)
 debug,disableSubsumption func(*Config)(bool,bool)
 statementKnown func(*silver.Assert)bool
 // Actual original selected pattern matching occurrence. Index
 // distinguishes FalseLit probe, guarded Assert, and final Assert.
 extractor func(*silver.Assert,int)bool
 failedModule func()bool
 failed func(*silver.Assert)(silver.PartialVerificationError,bool)
 partial *sourceExecutorAssertPartialWitness
 consumer *sourceWorkerConsumesWitness
 positive *sourceWorkerConsumeBooleanWitness
 falseSmoke *sourceExecutorAssertFalseWitness
 noSubsumption *sourceExecutorNoSubsumptionWitness
}
func(w *sourceExecutorAssertWitness)known(x *ExecutorT,v *WorkerVerifierImpl)bool{return w!=nil&&w.self==w&&sourceExecutorModuleKnown(x,w.executor)&&w.config!=nil&&w.debug!=nil&&w.disableSubsumption!=nil&&w.statementKnown!=nil&&w.extractor!=nil&&w.failedModule!=nil&&((w.failed!=nil&&w.partial==nil)||(w.failed==nil&&w.partial.known(w)))&&w.consumer.known(v)&&w.positive!=nil}
func sourceExecutorAssert(x *ExecutorT,s *State,stmt *silver.Assert,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceExecutorAssertWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceMethodExecutionStateKnown(s)||stmt==nil||stmt.Self()!=stmt||!w.statementKnown(stmt)||q==nil||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return nil,false}
 // Original prior case Assert(FalseLit) probe, selected nonmatch.
 if !w.extractor(stmt,1){return nil,false};if a,k:=stmt.Exp().(*silver.FalseLit);k{
  if s.sourceInitialState.isInPackage{return nil,false}
  return sourceExecutorAssertFalse(x,s,stmt,a,v,infos,q,w,w.falseSmoke)
 }
 // Original prior guarded Assert extractor and actual Config getter.
 if !w.extractor(stmt,2){return nil,false};guardedExp:=stmt.Exp()
 c,k:=w.config();if !k||c==nil||c!=v.sourceBase.config{return nil,false}
 disabled,k:=w.disableSubsumption(c);if !k{return nil,false};if disabled{return sourceExecutorAssertNoSubsumption(x,s,stmt,guardedExp,v,infos,q,w,w.noSubsumption)}
 // Actual final Assert branch and fresh partial verification error.
 if !w.extractor(stmt,3){return nil,false};a:=stmt.Exp()
 if !w.failedModule(){return nil,false};pve,k:=sourceExecutorAssertPartial(stmt,w);if !k{return nil,false}
 debug,k:=sourceExecutorDebugKnown(x,v,w.executor,w.config,w.debug);if !k||debug{return nil,false}
 tlcs,k:=silver.ScopedSourceProducerTopLevelConjuncts(a);if !k{return nil,false}
 analysis:=infos
 if tlcs.Len()>1{analysis,k=infos.WithoutSourceInfos().(*NoopAnalysisInfosT);if !k||analysis!=infos||!sourceNoopAnalysisKnown(analysis,infos.sourceNoop.witness){return nil,false}}
 if s.sourceInitialState.exhaleExt{return nil,false}
 consumer,k:=sourceConsumerModule(w.positive.module);if !k{return nil,false}
 return sourceWorkerConsumeOneSelected(consumer,s,a,pve,v,analysis,func(s1 *State,snap sourceoption.Option[Term],v1 *WorkerVerifierImpl)(VerificationResult,bool){
  // Original copy from consumed State, h and reserveHeaps from
  // independently captured original s. Both retained reserve list
  // cells canonical Nil in selected branch; exhaleExt is defaulted.
  prior:=s.sourceInitialState;o:=s1.sourceInitialState
  if !prior.reserveHeaps.IsEmpty()||!o.reserveHeaps.IsEmpty(){return nil,false}
  old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
  s1a,k:=sourceMethodNestedCopy(s1,old,prior.heap,230,w.consumer.state);if !k{return nil,false}
  debug,k:=sourceExecutorDebugKnown(x,v,w.executor,w.config,w.debug);if !k||debug{return nil,false}
  return q(s1a,v1)
 },w.consumer,w.positive)
}
