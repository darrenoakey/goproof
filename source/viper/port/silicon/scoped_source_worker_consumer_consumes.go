// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala96–140 actual selected Worker false returnSnap.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceWorkerConsumesWitness struct{
 self *sourceWorkerConsumesWitness
 worker *WorkerVerifierImpl
 listBufferModule,listBufferVarargs,seqModule func()bool
 pveKnown func(silver.PartialVerificationError)bool
 state *sourceMethodNestedStateWitness
}
func(w *sourceWorkerConsumesWitness)known(v *WorkerVerifierImpl)bool{return w!=nil&&w.self==w&&w.worker==v&&v!=nil&&sourceWorkerVerifierKnown(&v.WorkerVerifierBase)&&w.listBufferModule!=nil&&w.listBufferVarargs!=nil&&w.seqModule!=nil&&w.pveKnown!=nil&&w.state.known()}
func sourceWorkerConsumesEmpty(s *State,as silver.SourceDomainSeq[silver.Exp],pvef func(silver.Exp)(silver.PartialVerificationError,bool),v *WorkerVerifierImpl,analysis *NoopAnalysisInfosT,q func(*State,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerConsumesWitness)(VerificationResult,bool){
 if !w.known(v)||!sourceMethodExecutionStateKnown(s)||!sourceWorkerContractKnown(as)||pvef==nil||q==nil||analysis==nil||analysis.sourceNoop==nil||!sourceNoopAnalysisKnown(analysis,analysis.sourceNoop.witness){return nil,false}
 // Original two independent ListBuffer factories then full strict
 // List.foreach using whenExhaling, complete Seq.fill per a.
 allTlcs,k:=sourceProducerNewListBuffer[silver.Exp](w.listBufferModule,w.listBufferVarargs);if !k{return nil,false}
 allPves,k:=sourceProducerNewListBuffer[silver.PartialVerificationError](w.listBufferModule,w.listBufferVarargs);if !k{return nil,false}
 if !sourceWorkerContractEach(as,func(a silver.Exp)bool{
  exhaling,k:=silver.ScopedSourceConsumerWhenExhaling(a);if !k{return false}
  tlcs,k:=silver.ScopedSourceProducerTopLevelConjuncts(exhaling);if !k||!w.seqModule(){return false}
  n:=tlcs.Len();if int(int32(n))!=n{return false}
  pves,k:=sourcewriterlist.FillQualified(int32(n),func()(silver.PartialVerificationError,bool){p,k:=pvef(a);return p,k&&w.pveKnown(p)});if !k{return false}
  return allTlcs.AddAllList(tlcs)&&allPves.AddAllList(pves)
 }){return nil,false}
 tlcs,k:=allTlcs.Result();if !k{return nil,false}
 // Original consumeTlcs arguments s, s.h, tlcs, false, independent
 // allPves.result. Empty selected invokes continuation with None.
 heap:=s.sourceInitialState.heap
 pves,k:=allPves.Result();if !k||!tlcs.IsEmpty()||!pves.IsEmpty(){return nil,false}
 snap:=sourceoption.None[Term]()
 // Actual s1.copy(h=h1,partiallyConsumedHeap=s.partiallyConsumedHeap):
 // empty Q preserves s1==s and h1==h. Explicit both defaults omitted,
 // retained original partiallyConsumed Option and fresh original State.
 old,k:=s.sourceInitialState.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
 n,k:=sourceMethodNestedCopy(s,old,heap,26,w.state);if !k{return nil,false}
 // Original None.map never invokes finalizeConsumedSnapshot.
 return q(n,snap,v)
}
