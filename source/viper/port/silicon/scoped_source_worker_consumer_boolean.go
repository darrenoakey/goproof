// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala126–140,175–221,350–355 selected single ordinary
// Boolean consumptive rule and original first successful tryOrFail2.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceWorkerConsumeBooleanWitness struct{
 self *sourceWorkerConsumeBooleanWitness
 module *sourceConsumerModuleWitness
 hooks *sourceNoAnalysisHooksWitness
 infeasible *sourceInfeasiblePathWitness
 evalAssert *sourceConsumerEvalAssertWitness
 try *sourceWorkerTryOrFailWitness
 states *sourceMethodNestedStateWitness
 flowModule,recordClass func()bool
 log func(*WorkerVerifierImpl)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*ConsumeRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
 debug func(*logging.Logger,func()(string,bool))bool
 positionString,nodeString func(silver.Exp)(string,bool)
 stateString func(*DefaultStateFormatter,*State,*LayeredPathConditionStack)(string,bool)
 heapString func(*DefaultStateFormatter,*ListBackedHeap)(string,bool)
}
func(w *sourceWorkerConsumeBooleanWitness)known(x *ConsumerT,v *WorkerVerifierImpl)bool{
 return w!=nil&&w.self==w&&sourceConsumerModuleKnown(x,w.module)&&w.hooks!=nil&&w.infeasible!=nil&&w.evalAssert.known(x,v)&&w.try.known(v)&&w.states.known()&&w.flowModule!=nil&&w.recordClass!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil&&w.debug!=nil&&w.positionString!=nil&&w.nodeString!=nil&&w.stateString!=nil&&w.heapString!=nil
}
func sourceWorkerConsumeLog(v *WorkerVerifierImpl,w *sourceWorkerConsumeBooleanWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!v.sourceBase.symbEx.Known()||v.sourceBase.symbEx.IsEmpty(){return nil,false};return l,l==v.sourceBase.symbEx.Get()
}
func sourceWorkerConsumeHeapCopy(s *State,h *ListBackedHeap,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s)||!sourceStateHeapKnown(h)||!w.known(){return nil,false}
 o:=s.sourceInitialState;old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
 return sourceMethodNestedCopy(s,old,h,102,w)
}
func sourceWorkerConsumeBooleanTlc(x *ConsumerT,s *State,h *ListBackedHeap,a silver.Exp,pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*ListBackedHeap,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerConsumeBooleanWitness)(VerificationResult,bool){
 return sourceWorkerConsumeBooleanTlcSnap(x,s,h,a,false,pve,v,infos,q,w)
}
func sourceWorkerConsumeBooleanTlcSnap(x *ConsumerT,s *State,h *ListBackedHeap,a silver.Exp,returnSnap bool,pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*ListBackedHeap,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerConsumeBooleanWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceMethodExecutionStateKnown(s)||!sourceStateHeapKnown(h)||!sourceMethodBooleanContractKnown(a)||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness)||q==nil{return nil,false}
 // Original wrappedConsumeTlc fresh copy h, actual executionFlow
 // receiver before tryOrFail2 then h0 and fresh s0.copy(h=s.h).
 initial,k:=sourceWorkerConsumeHeapCopy(s,h,w.states);if !k||!w.flowModule(){return nil,false}
 return sourceWorkerTryOrFail2(initial,v,func(s0 *State,v1 *WorkerVerifierImpl,qs func(*State,*ListBackedHeap,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
  h0:=s0.sourceInitialState.heap
  s1,k:=sourceWorkerConsumeHeapCopy(s0,s.sourceInitialState.heap,w.states);if !k{return nil,false}
  // Original v1.symbExLog before actual record class then a,s1 and
  // independent original v.decider.pcs (same worker selected).
  log,k:=sourceWorkerConsumeLog(v1,w);if !k||!w.recordClass(){return nil,false}
  d,k:=v.Decider().(*DefaultDeciderT);if !k{return nil,false}
  pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
  record,k:=sourceMethodNewConsumeRecord(a,s1,pcs);if !k{return nil,false}
  id,k:=w.open(log,record);if !k{return nil,false}
  d,k=v1.Decider().(*DefaultDeciderT);if !k{return nil,false}
  hooks,k:=sourceDefaultDeciderAnalysisHooks(d,w.hooks);if !k{return nil,false}
  analysis,k:=sourceNoAnalysisEnterNode(hooks,infos,a.Info(),a,w.hooks);if !k{return nil,false}
  // Original consumeTlc feasible guard, by-name constant true and
  // analysisInfos unforced when false skip.
  inf,k:=sourceInfeasiblePathModule(w.infeasible);if !k{return nil,false}
  skip,k:=sourceInfeasibleCanSkipFalse(inf,v1,func()(bool,bool){return true,true},false,func()(*NoopAnalysisInfosT,bool){return analysis,true},w.infeasible);if !k||skip{return nil,false}
  logger:=v1.Logger();if logger==nil||!w.debug(logger,func()(string,bool){pos,k:=w.positionString(a);if !k{return "",false};text,k:=w.nodeString(a);return "\nCONSUME "+pos+": "+text,k}){return nil,false}
  logger=v1.Logger();if logger==nil||!w.debug(logger,func()(string,bool){
   formatter,k:=v1.StateFormatter().(*DefaultStateFormatter);if !k||formatter!=v1.sourceBase.formatter{return "",false}
   d,k:=v1.Decider().(*DefaultDeciderT);if !k{return "",false};p,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return "",false};return w.stateString(formatter,s1,p)
  }){return nil,false}
  logger=v1.Logger();if logger==nil||!w.debug(logger,func()(string,bool){
   formatter,k:=v1.StateFormatter().(*DefaultStateFormatter);if !k||formatter!=v1.sourceBase.formatter{return "",false};text,k:=w.heapString(formatter,h0);return "h = "+text,k
  }){return nil,false}
  if !s1.sourceInitialState.reserveHeaps.IsEmpty(){return nil,false}
  // Original regular-expression fallback, actual evalAndAssert then
  // Q(s2,h0,snap2,v2) and wrapped closeScope/try continuation.
  return sourceConsumerEvalAndAssertSnap(x,s1,a,returnSnap,pve,v1,analysis,func(s2 *State,snap sourceoption.Option[Term],v2 *WorkerVerifierImpl)(VerificationResult,bool){
   l,k:=sourceWorkerConsumeLog(v2,w);if !k||!w.close(l,id){return nil,false}
   return qs(s2,h0,snap,v2)
  },w.evalAssert)
 },q,w.try)
}
