// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala539–546 actual selected Exhale body after same exec2
// decorator, debug=false, concrete original Noop analysis.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceExecutorExhaleWitness struct{
 self *sourceExecutorExhaleWitness
 executor *sourceExecutorModuleWitness
 config func()(*Config,bool)
 debug func(*Config)(bool,bool)
 statementKnown func(*silver.Exhale)bool
 extractor func(*silver.Exhale)bool
 failedModule func()bool
 failed func(*silver.Exhale)(silver.PartialVerificationError,bool)
 consumer *sourceWorkerConsumesWitness
 positive *sourceWorkerConsumeBooleanWitness
}
func(w *sourceExecutorExhaleWitness)known(x *ExecutorT,v *WorkerVerifierImpl)bool{return w!=nil&&w.self==w&&sourceExecutorModuleKnown(x,w.executor)&&w.config!=nil&&w.debug!=nil&&w.statementKnown!=nil&&w.extractor!=nil&&w.failedModule!=nil&&w.failed!=nil&&w.consumer.known(v)&&w.positive!=nil}
func sourceExecutorExhale(x *ExecutorT,s *State,e *silver.Exhale,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceExecutorExhaleWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceMethodExecutionStateKnown(s)||e==nil||e.Self()!=e||!w.statementKnown(e)||q==nil||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return nil,false}
 // Original case Exhale actual extractor, a then ExhaleFailed module
 // and deferred partial verification error before independent debug.
 if !w.extractor(e){return nil,false};a:=e.Exp()
 if !w.failedModule(){return nil,false};pve,k:=w.failed(e);if !k{return nil,false}
 debug,k:=sourceExecutorDebugKnown(x,v,w.executor,w.config,w.debug);if !k||debug{return nil,false}
 // Original a.topLevelConjuncts.size > 1, concrete Noop identity
 // withoutSourceInfos only on positive branch.
 tlcs,k:=silver.ScopedSourceProducerTopLevelConjuncts(a);if !k{return nil,false}
 analysis:=infos
 if tlcs.Len()>1{analysis,k=infos.WithoutSourceInfos().(*NoopAnalysisInfosT);if !k||analysis!=infos||!sourceNoopAnalysisKnown(analysis,infos.sourceNoop.witness){return nil,false}}
 // Original imported consumer receiver and single-expression consume.
 consumer,k:=sourceConsumerModule(w.positive.module);if !k{return nil,false}
 return sourceWorkerConsumeOneSelected(consumer,s,a,pve,v,analysis,func(s1 *State,snap sourceoption.Option[Term],v1 *WorkerVerifierImpl)(VerificationResult,bool){
  debug,k:=sourceExecutorDebugKnown(x,v,w.executor,w.config,w.debug);if !k||debug{return nil,false}
  return q(s1,v1)
 },w.consumer,w.positive)
}
