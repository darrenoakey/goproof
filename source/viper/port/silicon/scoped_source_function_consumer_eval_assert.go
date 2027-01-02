// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala413–480 actual selected Main simple Boolean
// evalAndAssert, successful first nested tryOrFail0, returnSnap=false.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceFunctionConsumerEvalAssertWitness struct{
 self *sourceFunctionConsumerEvalAssertWitness
 module *sourceConsumerModuleWitness
 main *DefaultMainVerifierImpl
 evaluator *sourceFunctionEvalWitness
 assert *sourceDeciderAssertWitness
 try *sourceFunctionTryOrFailWitness
 states *sourceSpecificationStateWitness
 origin *silver.ScopedSourceSiliconOriginWitness
 magicWandModule,flowModule,optionModule func()bool
 quantificationProbe func(Term)(matched,known bool)
}
func(w *sourceFunctionConsumerEvalAssertWitness)known(x *ConsumerT,v *DefaultMainVerifierImpl)bool{
 return w!=nil&&w.self==w&&w.main==v&&v!=nil&&sourceMainVerifierKnown(&v.DefaultMainVerifierBase)&&sourceConsumerModuleKnown(x,w.module)&&w.evaluator!=nil&&w.assert!=nil&&w.try.known(v)&&w.states.known()&&w.try.state==w.states&&w.evaluator.states==w.states&&w.origin!=nil&&w.magicWandModule!=nil&&w.flowModule!=nil&&w.optionModule!=nil&&w.quantificationProbe!=nil
}
func sourceFunctionConsumerEvalAndAssert(x *ConsumerT,s *State,e silver.Exp,pve silver.PartialVerificationError,v *DefaultMainVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,sourceoption.Option[Term],*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionConsumerEvalAssertWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceSpecificationStateKnown(s)||!sourceFunctionProduceSimpleKnown(e)||q==nil||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return nil,false}
 // Actual original independent magicWandSupporter.getEvalHeap and
 // fresh State.copy before original flow tryOrFail0 receiver.
 if !w.magicWandModule(){return nil,false}
 s0,k:=sourceFunctionEvalCopy(s,s,132,w.states);if !k||!w.flowModule(){return nil,false}
 return sourceFunctionTryOrFail0(s0,v,func(s1 *State,v1 *DefaultMainVerifierImpl,qs func(*State,*DefaultMainVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
  evaluator,k:=sourceEvaluatorModule(w.evaluator.module);if !k{return nil,false}
  return sourceFunctionEvalSimple(evaluator,s1,e,pve,v1,infos,func(s2 *State,t Term,newExp sourceoption.Option[silver.Exp],v2 *DefaultMainVerifierImpl)(VerificationResult,bool){
   // Original Quantification extractor pattern selected concrete
   // non-quantifier, mandatory actual compiler match witness.
   matched,k:=w.quantificationProbe(t);if !k||matched{return nil,false}
   d,k:=v2.Decider().(*DefaultDeciderT);if !k||d!=v2.sourceBase.decider{return nil,false}
   return sourceDeciderAssertKnown(d,t,infos,func(success bool)(VerificationResult,bool){
    if !success{return nil,false} // actual failure/recording branch held
    // Original independent Decider assume receiver, t then
    // Option.when(debugOn) and independent OriginType.Internal.
    d,k:=v2.Decider().(*DefaultDeciderT);if !k||d!=v2.sourceBase.decider||!w.optionModule(){return nil,false}
    debug,k:=sourceConsumerDebug(x,w.module);if !k||debug{return nil,false}
    origin,k:=silver.ScopedSourceSiliconOriginInternal(w.origin);if !k{return nil,false}
    next,k:=infos.OverrideDependencyType2(origin).(*NoopAnalysisInfosT);if !k||next!=infos||!sourceNoopAnalysisKnown(next,infos.sourceNoop.witness){return nil,false}
    if !sourceDeciderAssumeExpNone(d,t,sourceoption.None[silver.Exp](),newExp,next,w.assert.assume){return nil,false}
    return qs(s2,v2)
   },w.assert)
  },w.evaluator)
 },func(s4 *State,v4 *DefaultMainVerifierImpl)(VerificationResult,bool){
  // Original fresh restoration from captured s and returnSnap=false
  // canonical None; no snapshot-supporter or Unit demand.
  restored,k:=sourceFunctionEvalCopy(s4,s,232,w.states);if !k{return nil,false}
  return q(restored,sourceoption.None[Term](),v4)
 },w.try)
}
