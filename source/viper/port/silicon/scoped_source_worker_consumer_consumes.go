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
 return sourceWorkerConsumesSelected(nil,s,as,pvef,v,analysis,q,w,nil)
}
func sourceWorkerConsumesSelected(consumer *ConsumerT,s *State,as silver.SourceDomainSeq[silver.Exp],pvef func(silver.Exp)(silver.PartialVerificationError,bool),v *WorkerVerifierImpl,analysis *NoopAnalysisInfosT,q func(*State,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerConsumesWitness,positive *sourceWorkerConsumeBooleanWitness)(VerificationResult,bool){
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
 pves,k:=allPves.Result();if !k{return nil,false}
 finish:=func(s1 *State,h1 *ListBackedHeap,snap sourceoption.Option[Term],v1 *WorkerVerifierImpl)(VerificationResult,bool){
  if !sourceMethodExecutionStateKnown(s1)||!snap.Known()||!snap.IsEmpty()||!sourceoption.Same(s1.sourceInitialState.partiallyConsumed,s.sourceInitialState.partiallyConsumed){return nil,false}
  old,k:=s1.sourceInitialState.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
  n,k:=sourceMethodNestedCopy(s1,old,h1,26,w.state);if !k{return nil,false}
  // Original None.map never invokes finalizeConsumedSnapshot.
  return q(n,snap,v1)
 }
 if tlcs.IsEmpty(){if !pves.IsEmpty(){return nil,false};return finish(s,heap,sourceoption.None[Term](),v)}
 if positive==nil||consumer==nil{return nil,false}
 return sourceWorkerConsumeBooleanTlcs(consumer,s,heap,tlcs,pves,v,analysis,finish,positive)
}
// Original consumeTlcs126–155 false returnSnap selected actual retained
// List receivers. Recursion enters only inside the wrapped continuation;
// both subsequent tail demands and the fresh snapshot tuple occur there.
type sourceConsumedSnapshotPair struct{first,second sourceoption.Option[Term]}
func sourceWorkerConsumeBooleanTlcs(x *ConsumerT,s *State,h *ListBackedHeap,tlcs sourcewriterlist.List[silver.Exp],pves sourcewriterlist.List[silver.PartialVerificationError],v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*ListBackedHeap,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerConsumeBooleanWitness)(VerificationResult,bool){
 return sourceWorkerConsumeBooleanTlcsSnap(x,s,h,tlcs,false,pves,v,infos,q,w)
}
func sourceWorkerConsumeBooleanTlcsSnap(x *ConsumerT,s *State,h *ListBackedHeap,tlcs sourcewriterlist.List[silver.Exp],returnSnap bool,pves sourcewriterlist.List[silver.PartialVerificationError],v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*ListBackedHeap,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerConsumeBooleanWitness)(VerificationResult,bool){
 if !tlcs.Known()||!pves.Known()||q==nil{return nil,false}
 if tlcs.IsEmpty(){if !returnSnap{return q(s,h,sourceoption.None[Term](),v)};if !w.known(x,v){return nil,false};snap,k:=sourceConsumerSnapshotOption(v,true,w.evalAssert.snapshots);if !k{return nil,false};return q(s,h,snap,v)}
 if pves.IsEmpty(){return nil,false}
 a:=sourcewriterlist.Head(tlcs)
 pve:=sourcewriterlist.Head(pves)
 if sourcewriterlist.DropOne(tlcs).IsEmpty(){return sourceWorkerConsumeBooleanTlcSnap(x,s,h,a,returnSnap,pve,v,infos,q,w)}
 return sourceWorkerConsumeBooleanTlcSnap(x,s,h,a,returnSnap,pve,v,infos,func(s1 *State,h1 *ListBackedHeap,snap1 sourceoption.Option[Term],v1 *WorkerVerifierImpl)(VerificationResult,bool){
  return sourceWorkerConsumeBooleanTlcsSnap(x,s1,h1,sourcewriterlist.DropOne(tlcs),returnSnap,sourcewriterlist.DropOne(pves),v1,infos,func(s2 *State,h2 *ListBackedHeap,snap2 sourceoption.Option[Term],v2 *WorkerVerifierImpl)(VerificationResult,bool){
   paired:=&sourceConsumedSnapshotPair{snap1,snap2}
   if !paired.first.Known()||!paired.second.Known(){return nil,false}
   // Original first Some/Some case and true returnSnap; Some receiver
   // before actual snapshotSupporter, independent tail then Combine.
   if paired.first.IsDefined()&&paired.second.IsDefined()&&returnSnap{
    s0,s1:=paired.first.Get(),paired.second.Get()
    effects:=w.evalAssert.snapshots
    if effects==nil||effects.someModule==nil||!effects.someModule(){return nil,false}
    support,k:=v2.SnapshotSupporter().(*DefaultSnapshotSupporter);if !k||support!=v2.sourceBase.snapshot||!effects.known(support){return nil,false}
    result,k:=sourceConsumerCombineSnapshot(v2,s2,s0,s1,a,sourcewriterlist.DropOne(tlcs),effects);if !k{return nil,false}
    return q(s2,h2,result,v2)
   }
   // Original None/None case and false returnSnap.
   if paired.first.IsEmpty()&&paired.second.IsEmpty()&&!returnSnap{return q(s2,h2,sourceoption.None[Term](),v2)}
   // Other unexpected snapshot exception held.
   return nil,false
  },w)
 },w)
}
