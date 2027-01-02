// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala82–93,158–164 actual consume(single expression) and
// consumeR, selected false returnSnap, source Boolean conjuncts.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
func sourceWorkerConsumeOneSelected(x *ConsumerT,s *State,a silver.Exp,pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerConsumesWitness,positive *sourceWorkerConsumeBooleanWitness)(VerificationResult,bool){
 if !w.known(v)||!positive.known(x,v)||!sourceMethodExecutionStateKnown(s)||!w.pveKnown(pve)||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness)||q==nil{return nil,false}
 // Original actual a.whenExhaling then consumeR(s,s.h,...).
 inhaling,k:=silver.ScopedSourceConsumerWhenExhaling(a);if !k{return nil,false}
 heap:=s.sourceInitialState.heap
 // Original consumeR actual topLevelConjuncts and independent
 // Seq.fill by-name already retained pve for each conjunct.
 tlcs,k:=silver.ScopedSourceProducerTopLevelConjuncts(inhaling);if !k||!w.seqModule(){return nil,false}
 n:=tlcs.Len();if int(int32(n))!=n{return nil,false}
 pves,k:=sourcewriterlist.FillQualified(int32(n),func()(silver.PartialVerificationError,bool){return pve,true});if !k{return nil,false}
 return sourceWorkerConsumeBooleanTlcs(x,s,heap,tlcs,pves,v,infos,func(s1 *State,h1 *ListBackedHeap,snap sourceoption.Option[Term],v1 *WorkerVerifierImpl)(VerificationResult,bool){
  // Original consume outer copy(h=h1,partiallyConsumedHeap =
  // original s.partiallyConsumedHeap). Selected unchanged retained
  // Option cell, None.map skips finalizeConsumedSnapshot.
  if !sourceMethodExecutionStateKnown(s1)||!snap.Known()||!snap.IsEmpty()||!sourceoption.Same(s1.sourceInitialState.partiallyConsumed,s.sourceInitialState.partiallyConsumed){return nil,false}
  old,k:=s1.sourceInitialState.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
  next,k:=sourceMethodNestedCopy(s1,old,h1,26,w.state);if !k{return nil,false}
  return q(next,snap,v1)
 },positive)
}
