// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala524–537 actual selected Inhale True literal and
// ordinary nonliteral Boolean branch with normal producer.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceExecutorInhaleWitness struct{
 self *sourceExecutorInhaleWitness
 executor *sourceExecutorModuleWitness
 config func()(*Config,bool)
 debug func(*Config)(bool,bool)
 statementKnown func(*silver.Inhale)bool
 extractor func(*silver.Inhale)bool
 failedModule func()bool
 failed func(*silver.Inhale)(silver.PartialVerificationError,bool)
 utilsModule,optionModule func()bool
 fresh func(Decider,Sort,sourceoption.Option[silver.PType])(*Var,bool)
 producer *sourceWorkerProducesWitness
 positive *sourceWorkerProduceBooleanWitness
 infeasible *sourceInfeasiblePathWitness
 analyzeInfeasiblePaths func(*Config)(bool,bool)
 successModule func()bool
}
func(w *sourceExecutorInhaleWitness)known(x *ExecutorT,v *WorkerVerifierImpl)bool{return w!=nil&&w.self==w&&sourceExecutorModuleKnown(x,w.executor)&&w.config!=nil&&w.debug!=nil&&w.statementKnown!=nil&&w.extractor!=nil&&w.failedModule!=nil&&w.failed!=nil&&w.utilsModule!=nil&&w.optionModule!=nil&&w.fresh!=nil&&w.producer.known(v)&&w.positive!=nil}
func sourceExecutorInhale(x *ExecutorT,s *State,stmt *silver.Inhale,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceExecutorInhaleWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceMethodExecutionStateKnown(s)||stmt==nil||stmt.Self()!=stmt||!w.statementKnown(stmt)||q==nil||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return nil,false}
 if !w.extractor(stmt){return nil,false};a:=stmt.Exp()
 if !sourceMethodBooleanContractKnown(a){return nil,false}
 switch a.(type){
 case *silver.FalseLit:
  // Original guard actual InfeasiblePath module and current config
  // through skipInfeasiblePaths; selected true returns fresh Success
  // directly, does not invoke the enclosing execution Q.
  inf,k:=sourceInfeasiblePathModule(w.infeasible);if !k{return nil,false}
  skip,k:=sourceInfeasibleSkipPaths(inf,v,w.infeasible,w.config,w.analyzeInfeasiblePaths);if !k||!skip||w.successModule==nil||!w.successModule(){return nil,false}
  return sourceNewSiliconSuccess()
 case *silver.TrueLit:return q(s,v)
 }
 debug,k:=sourceExecutorDebugKnown(x,v,w.executor,w.config,w.debug);if !k||debug{return nil,false}
 // Original producer receiver before s0,freshSnap actual utils,
 // a and independent InhaleFailed companion/partial error.
 producer,k:=sourceProducerModule(w.positive.module);if !k||!w.utilsModule(){return nil,false}
 sf:=&sourceWorkerProducerSnapshotFunction{apply:func(sort Sort,worker *WorkerVerifierImpl)(Term,bool){
  dec:=worker.Decider();if dec==nil||!w.optionModule(){return nil,false}
  c,k:=w.config();if !k||c==nil||c!=worker.sourceBase.config{return nil,false}
  enabled,k:=w.debug(c);if !k||enabled{return nil,false}
  return w.fresh(dec,sort,sourceoption.None[silver.PType]())
 }};sf.self=sf
 if !w.failedModule(){return nil,false};pve,k:=w.failed(stmt);if !k{return nil,false}
 return sourceWorkerProduceOneSelected(producer,s,sf,a,pve,v,infos,func(s1 *State,v1 *WorkerVerifierImpl)(VerificationResult,bool){
  // Original v1.decider.prover before Config saturation module and
  // afterInhale option (fourth retained field).
  d,k:=v1.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
  prover,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||prover!=d.sourceDecider.prover{return nil,false}
  c,k:=w.config();if !k||c==nil||c!=v1.sourceBase.config||c.sourceSaturation==nil{return nil,false}
  timeouts,k:=sourceConfigSaturationModule(c,c.sourceSaturation);if !k||!sourceConfigSaturationModuleKnown(timeouts,c,c.sourceSaturation)||!sourceZ3BoundSaturate(prover,timeouts.sourceTimeouts.values[3]){return nil,false}
  // Original independent a.isInstanceOf[FalseLit] false in selection.
  if _,falseLiteral:=a.(*silver.FalseLit);falseLiteral{return nil,false}
  debug,k:=sourceExecutorDebugKnown(x,v,w.executor,w.config,w.debug);if !k||debug{return nil,false}
  return q(s1,v1)
 },w.producer,w.positive)
}
