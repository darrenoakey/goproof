// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala175–221/350–355 actual selected Main wrapped pure
// Boolean consumeTlc, first success outer tryOrFail2.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/logging")
type sourceFunctionConsumeBooleanWitness struct{
 self *sourceFunctionConsumeBooleanWitness
 main *DefaultMainVerifierImpl
 module *sourceConsumerModuleWitness
 hooks *sourceNoAnalysisHooksWitness
 infeasible *sourceInfeasiblePathWitness
 branch *sourceDeciderBranchWitness
 evalAssert *sourceFunctionConsumerEvalAssertWitness
 try *sourceFunctionTryOrFailWitness
 states *sourceSpecificationStateWitness
 flowModule,recordClass func()bool
 log func(*DefaultMainVerifierImpl)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*ConsumeRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
 debug func(*logging.Logger,func()(string,bool))bool
 positionString,nodeString func(silver.Exp)(string,bool)
 stateString func(*DefaultStateFormatter,*State,*LayeredPathConditionStack)(string,bool)
 heapString func(*DefaultStateFormatter,*ListBackedHeap)(string,bool)
}
func(w *sourceFunctionConsumeBooleanWitness)known(x *ConsumerT,v *DefaultMainVerifierImpl)bool{
 return w!=nil&&w.self==w&&w.main==v&&v!=nil&&sourceMainVerifierKnown(&v.DefaultMainVerifierBase)&&sourceConsumerModuleKnown(x,w.module)&&w.hooks!=nil&&w.infeasible!=nil&&w.branch!=nil&&w.evalAssert.known(x,v)&&w.try.known(v)&&w.states.known()&&w.try.state==w.states&&w.evalAssert.states==w.states&&w.evalAssert.try==w.try&&w.flowModule!=nil&&w.recordClass!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil&&w.debug!=nil&&w.positionString!=nil&&w.nodeString!=nil&&w.stateString!=nil&&w.heapString!=nil
}
func sourceFunctionConsumeLog(v *DefaultMainVerifierImpl,w *sourceFunctionConsumeBooleanWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!v.sourceBase.symbEx.Known()||v.sourceBase.symbEx.IsEmpty(){return nil,false};return l,l==v.sourceBase.symbEx.Get()
}
func sourceFunctionConsumerSkipFalse(v *DefaultMainVerifierImpl,w *sourceFunctionConsumeBooleanWitness)bool{
 inf,k:=sourceInfeasiblePathModule(w.infeasible);if !k||!sourceInfeasiblePathKnown(inf,w.infeasible){return false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider||!w.branch.known(d){return false}
 cfg,k:=w.branch.config();if !k||cfg!=v.sourceBase.config{return false}
 enabled,k:=w.branch.analyze(cfg);if !k{return false};if !enabled{return true}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return false};infeasible,k:=sourcePathStackMarkedInfeasible(pcs);return k&&!infeasible
}
func sourceFunctionConsumeBooleanTlc(x *ConsumerT,s *State,h *ListBackedHeap,a silver.Exp,pve silver.PartialVerificationError,v *DefaultMainVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*ListBackedHeap,sourceoption.Option[Term],*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionConsumeBooleanWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceSpecificationStateKnown(s)||!sourceStateHeapKnown(h)||s.sourceInitialState.heap!=h||!sourceFunctionProduceSimpleKnown(a)||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness)||q==nil{return nil,false}
 // Original wrappedConsumeTlc fresh heap copy before flow receiver
 // and original first-success tryOrFail2, selected same retained heap.
 initial,k:=sourceFunctionEvalCopy(s,s,102,w.states);if !k||!w.flowModule(){return nil,false}
 return sourceFunctionTryOrFail2(initial,v,func(s0 *State,v1 *DefaultMainVerifierImpl,qs func(*State,*ListBackedHeap,sourceoption.Option[Term],*DefaultMainVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
  h0:=s0.sourceInitialState.heap
  s1,k:=sourceFunctionEvalCopy(s0,s,102,w.states);if !k{return nil,false}
  // Original v1 log receiver, new record a,s1,v.decider.pcs.
  log,k:=sourceFunctionConsumeLog(v1,w);if !k||!w.recordClass(){return nil,false}
  d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider{return nil,false}
  pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
  record,k:=sourceMethodNewConsumeRecord(a,s1,pcs);if !k{return nil,false}
  id,k:=w.open(log,record);if !k{return nil,false}
  d,k=v1.Decider().(*DefaultDeciderT);if !k||d!=v1.sourceBase.decider{return nil,false}
  hooks,k:=sourceDefaultDeciderAnalysisHooks(d,w.hooks);if !k{return nil,false}
  analysis,k:=sourceNoAnalysisEnterNode(hooks,infos,a.Info(),a,w.hooks);if !k||!sourceFunctionConsumerSkipFalse(v1,w){return nil,false}
  // Original three independent by-name logger occurrences.
  logger:=v1.Logger();if logger==nil||!w.debug(logger,func()(string,bool){pos,k:=w.positionString(a);if !k{return "",false};text,k:=w.nodeString(a);return "\nCONSUME "+pos+": "+text,k}){return nil,false}
  logger=v1.Logger();if logger==nil||!w.debug(logger,func()(string,bool){
   formatter,k:=v1.StateFormatter().(*DefaultStateFormatter);if !k||formatter!=v1.sourceBase.formatter{return "",false}
   d,k:=v1.Decider().(*DefaultDeciderT);if !k{return "",false};p,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return "",false};return w.stateString(formatter,s1,p)
  }){return nil,false}
  logger=v1.Logger();if logger==nil||!w.debug(logger,func()(string,bool){
   formatter,k:=v1.StateFormatter().(*DefaultStateFormatter);if !k||formatter!=v1.sourceBase.formatter{return "",false};text,k:=w.heapString(formatter,h0);return "h = "+text,k
  }){return nil,false}
  if !s1.sourceInitialState.reserveHeaps.IsEmpty(){return nil,false}
  // Actual regular ordinary Boolean fallback and selected returnSnap
  // false; original Q(s2,h0,None,v2) after independent closeScope.
  return sourceFunctionConsumerEvalAndAssert(x,s1,a,pve,v1,analysis,func(s2 *State,snap sourceoption.Option[Term],v2 *DefaultMainVerifierImpl)(VerificationResult,bool){
   l,k:=sourceFunctionConsumeLog(v2,w);if !k||!w.close(l,id){return nil,false}
   return qs(s2,h0,snap,v2)
  },w.evalAssert)
 },q,w.try)
}
