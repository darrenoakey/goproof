// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala413–480 selected known-true ordinary Boolean,
// false returnSnap, actual original nested tryOrFail0.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceConsumerEvalAssertWitness struct{
 self *sourceConsumerEvalAssertWitness
 module *sourceConsumerModuleWitness
 evaluator *sourceEvaluatorBooleanWitness
 assert *sourceDeciderAssertWitness
 try *sourceWorkerTryOrFailWitness
 states *sourceMethodNestedStateWitness
 origin *silver.ScopedSourceSiliconOriginWitness
 failure *sourceConsumerAssertFailureWitness
 snapshots *sourceConsumerReturnSnapWitness
 magicWandModule,flowModule,optionModule func()bool
 quantificationProbe func(Term)(matched,known bool)
}
func(w *sourceConsumerEvalAssertWitness)known(x *ConsumerT,v *WorkerVerifierImpl)bool{
 return w!=nil&&w.self==w&&sourceConsumerModuleKnown(x,w.module)&&w.evaluator!=nil&&w.assert!=nil&&w.try.known(v)&&w.states.known()&&w.origin!=nil&&w.magicWandModule!=nil&&w.flowModule!=nil&&w.optionModule!=nil&&w.quantificationProbe!=nil
}
func sourceConsumerEvalAndAssert(x *ConsumerT,s *State,e silver.Exp,pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceConsumerEvalAssertWitness)(VerificationResult,bool){
 return sourceConsumerEvalAndAssertSnap(x,s,e,false,pve,v,infos,q,w)
}
func sourceConsumerEvalAndAssertSnap(x *ConsumerT,s *State,e silver.Exp,returnSnap bool,pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceConsumerEvalAssertWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceMethodExecutionStateKnown(s)||!sourceMethodBooleanContractKnown(e)||q==nil||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return nil,false}
 // Original independent magicWandSupporter.getEvalHeap then fresh
 // State.copy(h,reserveHeaps=Nil,exhaleExt=false).
 if !w.magicWandModule(){return nil,false}
 s0,k:=sourceEvaluatorEnterState(s,w.states);if !k||!w.flowModule(){return nil,false}
 return sourceWorkerTryOrFail0(s0,v,func(s1 *State,v1 *WorkerVerifierImpl,qs func(*State,*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
  eval,k:=sourceEvaluatorModule(w.evaluator.module);if !k{return nil,false}
  return sourceEvaluatorBoolean(eval,s1,e,pve,v1,infos,func(s2 *State,t Term,newExp sourceoption.Option[silver.Exp],v2 *WorkerVerifierImpl)(VerificationResult,bool){
   // Original termToAssert pattern Quantification extractor, selected
   // false actual probe, original fallback retains t.
   matched,k:=w.quantificationProbe(t);if !k||matched{return nil,false}
   d,k:=v2.Decider().(*DefaultDeciderT);if !k{return nil,false}
   return sourceDeciderAssertKnown(d,t,infos,func(success bool)(VerificationResult,bool){
    if !success{return sourceConsumerAssertFailure(x,s2,t,e,newExp,pve,v2,infos,qs,w,w.failure)}
    // Original actual decider receiver before t/Option.when(debugOn)
    // then eNew and independent overrideDependencyType Internal.
    d,k:=v2.Decider().(*DefaultDeciderT);if !k||!w.optionModule(){return nil,false}
    debug,k:=sourceConsumerDebug(x,w.module);if !k||debug{return nil,false}
    origin,k:=silver.ScopedSourceSiliconOriginInternal(w.origin);if !k{return nil,false}
    next,k:=infos.OverrideDependencyType2(origin).(*NoopAnalysisInfosT);if !k||next!=infos||!sourceNoopAnalysisKnown(next,infos.sourceNoop.witness){return nil,false}
    if !sourceDeciderAssumeExpNone(d,t,sourceoption.None[silver.Exp](),newExp,next,w.assert.assume){return nil,false}
    return qs(s2,v2)
   },w.assert)
  },w.evaluator)
 },func(s4 *State,v4 *WorkerVerifierImpl)(VerificationResult,bool){
  // Original fresh restoration from independently captured s then
  // returnSnap Some(actual v4.snapshotSupporter.unitSnapshot) or None.
  restored,k:=sourceEvaluatorRestoreHeapState(s4,s,w.states);if !k{return nil,false}
  snap,k:=sourceConsumerSnapshotOption(v4,returnSnap,w.snapshots);if !k{return nil,false}
  return q(restored,snap,v4)
 },w.try)
}
