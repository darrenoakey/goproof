// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala96–155 selected Main pure Boolean top-level
// postcondition, actual strict receiver and first-success wrapper.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceFunctionConsumeSelectedWitness struct{
 self *sourceFunctionConsumeSelectedWitness
 empty *sourceFunctionConsumeEmptyWitness
 positive *sourceFunctionConsumeBooleanWitness
 seqModule func()bool
 pveKnown func(silver.PartialVerificationError)bool
}
func(w *sourceFunctionConsumeSelectedWitness)known(x *ConsumerT,v *DefaultMainVerifierImpl)bool{
 return w!=nil&&w.self==w&&w.empty.known(x,v)&&w.positive.known(x,v)&&w.empty.module==w.positive.module&&w.empty.state==w.positive.states&&w.seqModule!=nil&&w.pveKnown!=nil
}
func sourceFunctionConsumesSelected(x *ConsumerT,s *State,as sourcewriterlist.List[silver.Exp],pvef func(silver.Exp)(silver.PartialVerificationError,bool),v *DefaultMainVerifierImpl,analysis *NoopAnalysisInfosT,q func(*State,sourceoption.Option[Term],*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionConsumeSelectedWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceSpecificationStateKnown(s)||s.sourceInitialState.specification.w!=w.empty.state||!as.Known()||pvef==nil||q==nil||analysis==nil||analysis.sourceNoop==nil||!sourceNoopAnalysisKnown(analysis,analysis.sourceNoop.witness){return nil,false}
 // Actual original two independent mutable ListBuffer() factories.
 allTlcs,k:=sourceProducerNewListBuffer[silver.Exp](w.empty.listBufferModule,w.empty.listBufferVarargs);if !k{return nil,false}
 allPves,k:=sourceProducerNewListBuffer[silver.PartialVerificationError](w.empty.listBufferModule,w.empty.listBufferVarargs);if !k{return nil,false}
 // Original actual List.foreach. Per assertion whenExhaling then
 // topLevelConjuncts, complete Seq.fill before separate +=+.
 if !sourcewriterlist.Forall(as,func(a silver.Exp)bool{
  exhaling,k:=silver.ScopedSourceConsumerWhenExhaling(a);if !k{return false}
  tlcs,k:=silver.ScopedSourceProducerTopLevelConjuncts(exhaling);if !k||!w.seqModule(){return false}
  n:=tlcs.Len();if int(int32(n))!=n{return false}
  pves,k:=sourcewriterlist.FillQualified(int32(n),func()(silver.PartialVerificationError,bool){p,k:=pvef(a);return p,k&&w.pveKnown(p)});if !k{return false}
  return allTlcs.AddAllList(tlcs)&&allPves.AddAllList(pves)
 }){return nil,false}
 tlcs,k:=allTlcs.Result();if !k{return nil,false}
 h:=s.sourceInitialState.heap
 pves,k:=allPves.Result();if !k{return nil,false}
 finish:=func(s1 *State,h1 *ListBackedHeap,snap sourceoption.Option[Term],v1 *DefaultMainVerifierImpl)(VerificationResult,bool){
  if !sourceSpecificationStateKnown(s1)||!snap.Known()||!snap.IsEmpty()||s1.sourceInitialState.heap!=h1||h1!=h{return nil,false}
  // Original explicit h=h1 and captured s.partiallyConsumedHeap.
  n,k:=sourceFunctionEvalCopy(s1,s,26,w.empty.state);if !k{return nil,false}
  return q(n,snap,v1)
 }
 return sourceFunctionConsumeTlcsNoSnapshot(x,s,h,tlcs,pves,v,analysis,finish,w.positive)
}
// Original consumeTlcs: selected returnSnap=false across actual
// retained strict Lists. Each recursive tail is demanded inside Q.
func sourceFunctionConsumeTlcsNoSnapshot(x *ConsumerT,s *State,h *ListBackedHeap,tlcs sourcewriterlist.List[silver.Exp],pves sourcewriterlist.List[silver.PartialVerificationError],v *DefaultMainVerifierImpl,analysis *NoopAnalysisInfosT,q func(*State,*ListBackedHeap,sourceoption.Option[Term],*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionConsumeBooleanWitness)(VerificationResult,bool){
 if !tlcs.Known()||!pves.Known()||q==nil{return nil,false}
 // Original independent head and pves.head before tlcs.tail.isEmpty.

 if tlcs.IsEmpty(){if !pves.IsEmpty(){return nil,false};return q(s,h,sourceoption.None[Term](),v)}
 if pves.IsEmpty(){return nil,false}
 a:=sourcewriterlist.Head(tlcs);pve:=sourcewriterlist.Head(pves)
 if !sourceFunctionContractKnown(a){return nil,false}
 if sourcewriterlist.DropOne(tlcs).IsEmpty(){return sourceFunctionConsumeBooleanTlc(x,s,h,a,pve,v,analysis,q,w)}
 return sourceFunctionConsumeBooleanTlc(x,s,h,a,pve,v,analysis,func(s1 *State,h1 *ListBackedHeap,snap1 sourceoption.Option[Term],v1 *DefaultMainVerifierImpl)(VerificationResult,bool){
  return sourceFunctionConsumeTlcsNoSnapshot(x,s1,h1,sourcewriterlist.DropOne(tlcs),sourcewriterlist.DropOne(pves),v1,analysis,func(s2 *State,h2 *ListBackedHeap,snap2 sourceoption.Option[Term],v2 *DefaultMainVerifierImpl)(VerificationResult,bool){
   // Original fresh (snap1,snap2) primary and ordered Some/Some then
   // None/None match; selected false returnSnap and None/None only.
   pair:=&sourceConsumedSnapshotPair{snap1,snap2}
   if !pair.first.Known()||!pair.second.Known(){return nil,false}
   if pair.first.IsDefined()&&pair.second.IsDefined(){return nil,false}
   if pair.first.IsEmpty()&&pair.second.IsEmpty(){return q(s2,h2,sourceoption.None[Term](),v2)}
   return nil,false // original unexpected result exception held
  },w)
 },w)
}
