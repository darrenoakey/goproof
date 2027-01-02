// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Producer.scala120–154 actual Worker selected source produces.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceWorkerProducerSnapshotFunction struct{
 self *sourceWorkerProducerSnapshotFunction
 apply func(Sort,*WorkerVerifierImpl)(Term,bool)
}
func(sf *sourceWorkerProducerSnapshotFunction)known()bool{return sf!=nil&&sf.self==sf&&sf.apply!=nil}
type sourceWorkerProducesWitness struct{
 self *sourceWorkerProducesWitness
 worker *WorkerVerifierImpl
 listBufferModule,listBufferVarargs,seqModule func()bool
 pveKnown func(silver.PartialVerificationError)bool
}
func(w *sourceWorkerProducesWitness)known(v *WorkerVerifierImpl)bool{return w!=nil&&w.self==w&&w.worker==v&&v!=nil&&sourceWorkerVerifierKnown(&v.WorkerVerifierBase)&&w.listBufferModule!=nil&&w.listBufferVarargs!=nil&&w.seqModule!=nil&&w.pveKnown!=nil}
type sourceWorkerProducerPrepared struct{
 self *sourceWorkerProducerPrepared
 s *State;v *WorkerVerifierImpl;w *sourceWorkerProducesWitness
 sf *sourceWorkerProducerSnapshotFunction
 as sourcewriterlist.List[silver.Exp]
 pves sourcewriterlist.List[silver.PartialVerificationError]
 analysis *NoopAnalysisInfosT
}
func sourceWorkerProducerPrepare(s *State,sf *sourceWorkerProducerSnapshotFunction,as silver.SourceDomainSeq[silver.Exp],pvef func(silver.Exp)(silver.PartialVerificationError,bool),v *WorkerVerifierImpl,analysis *NoopAnalysisInfosT,w *sourceWorkerProducesWitness)(*sourceWorkerProducerPrepared,bool){
 if !w.known(v)||!sourceMethodExecutionStateKnown(s)||!sf.known()||!sourceWorkerContractKnown(as)||pvef==nil||analysis==nil||analysis.sourceNoop==nil||!sourceNoopAnalysisKnown(analysis,analysis.sourceNoop.witness){return nil,false}
 allTlcs,k:=sourceProducerNewListBuffer[silver.Exp](w.listBufferModule,w.listBufferVarargs);if !k{return nil,false}
 allPves,k:=sourceProducerNewListBuffer[silver.PartialVerificationError](w.listBufferModule,w.listBufferVarargs);if !k{return nil,false}
 // Original full strict retained List.foreach; two actual mutable
 // buffer additions after complete tlcs / Seq.fill, independent.
 if !sourceWorkerContractEach(as,func(a silver.Exp)bool{
  inhaling,k:=silver.ScopedSourceProducerWhenInhaling(a);if !k{return false}
  tlcs,k:=silver.ScopedSourceProducerTopLevelConjuncts(inhaling);if !k||!w.seqModule(){return false}
  n:=tlcs.Len();if int(int32(n))!=n{return false}
  pves,k:=sourcewriterlist.FillQualified(int32(n),func()(silver.PartialVerificationError,bool){p,k:=pvef(a);return p,k&&w.pveKnown(p)});if !k{return false}
  return allTlcs.AddAllList(tlcs)&&allPves.AddAllList(pves)
 }){return nil,false}
 tlcs,k:=allTlcs.Result();if !k{return nil,false}
 // Actual worker.snapshotSupporter getter then inherited default
 // adaptProduceSnapshotFunction returns exact source function owner.
 snap,k:=v.SnapshotSupporter().(*DefaultSnapshotSupporter);if !k||snap!=v.sourceBase.snapshot||!snap.sourceSnapshot.known(snap){return nil,false}
 adapted:=sf
 pves,k:=allPves.Result();if !k{return nil,false}
 r:=&sourceWorkerProducerPrepared{s:s,v:v,w:w,sf:adapted,as:tlcs,pves:pves,analysis:analysis};r.self=r;return r,true
}
func sourceWorkerProducerTlcsEmpty(r *sourceWorkerProducerPrepared,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
 if r==nil||r.self!=r||!r.w.known(r.v)||!sourceMethodExecutionStateKnown(r.s)||!r.sf.known()||!r.as.Known()||!r.pves.Known()||q==nil{return nil,false}
 if !r.as.IsEmpty()||!r.pves.IsEmpty(){return nil,false}
 return q(r.s,r.v)
}

// Concrete source family is a technical view, not a collection
// conversion. Original List.foreach or fitting Vector.foreach direct
// array traversal, complete per-element callbacks in source order.
func sourceWorkerContractKnown(as silver.SourceDomainSeq[silver.Exp])bool{if _,k:=silver.ScopedSourceSiliconDomainSeqList(as);k{return true};v,k:=silver.ScopedSourceSiliconDomainSeqVector(as);return k&&v.Len()<=32}
func sourceWorkerContractEach(as silver.SourceDomainSeq[silver.Exp],f func(silver.Exp)bool)bool{
 if f==nil{return false};if l,k:=silver.ScopedSourceSiliconDomainSeqList(as);k{return sourcewriterlist.Forall(l,f)}
 v,k:=silver.ScopedSourceSiliconDomainSeqVector(as);if !k||v.Len()>32{return false}
 for i:=0;i<v.Len();i++{if !f(v.At(i)){return false}};return true
}
