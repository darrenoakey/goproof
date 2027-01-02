// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala96–155 selected Main single pure Boolean top-level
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
 if !w.known(x,v)||!sourceSpecificationStateKnown(s)||s.sourceInitialState.specification.w!=w.empty.state||!as.Known()||as.Len()>1||pvef==nil||q==nil||analysis==nil||analysis.sourceNoop==nil||!sourceNoopAnalysisKnown(analysis,analysis.sourceNoop.witness){return nil,false}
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
 // Original consumeTlcs empty false None, or head then independent
 // pves.head before actual tail.isEmpty and wrappedConsumeTlc.
 if tlcs.IsEmpty(){if !pves.IsEmpty(){return nil,false};return finish(s,h,sourceoption.None[Term](),v)}
 if pves.IsEmpty(){return nil,false}
 a:=sourcewriterlist.Head(tlcs);pve:=sourcewriterlist.Head(pves)
 if !sourcewriterlist.DropOne(tlcs).IsEmpty()||!sourceFunctionProduceSimpleKnown(a){return nil,false}
 return sourceFunctionConsumeBooleanTlc(x,s,h,a,pve,v,analysis,finish,w.positive)
}
