// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Producer.scala120–154 selected retained List contract prefix
// and produceTlcs empty continuation; actual nonempty symbolic rules held.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceProducerSnapshotFunction struct{
 self *sourceProducerSnapshotFunction
 apply func(Sort,*DefaultMainVerifierImpl)(Term,bool)
}
func(sf *sourceProducerSnapshotFunction)known()bool{return sf!=nil&&sf.self==sf&&sf.apply!=nil}
type sourceProducerProducesWitness struct{
 self *sourceProducerProducesWitness
 verifier *DefaultMainVerifierImpl
 listBufferModule,listBufferVarargs,seqModule func()bool
 pveKnown func(silver.PartialVerificationError)bool
}
func(w *sourceProducerProducesWitness)known(v *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.verifier==v&&v!=nil&&sourceMainVerifierKnown(&v.DefaultMainVerifierBase)&&w.listBufferModule!=nil&&w.listBufferVarargs!=nil&&w.seqModule!=nil&&w.pveKnown!=nil}
type sourceProducerPrepared struct{
 self *sourceProducerPrepared
 s *State;v *DefaultMainVerifierImpl;w *sourceProducerProducesWitness
 sf *sourceProducerSnapshotFunction
 as sourcewriterlist.List[silver.Exp]
 pves sourcewriterlist.List[silver.PartialVerificationError]
 analysis *NoopAnalysisInfosT
}
func sourceProducerNewListBuffer[A any](module,varargs func()bool)(*sourcewriterlist.SourceAppendOnlyListBuffer[A],bool){
 if module==nil||varargs==nil||!module()||!varargs(){return nil,false}
 // Original ListBuffer.apply(empty varargs) -> from, fresh mutable
 // buffer then actual canonical empty suffix iterator.
 b:=sourcewriterlist.NewSourceAppendOnlyListBuffer[A]()
 return b,b.AddAllList(sourcewriterlist.Nil[A]())
}
func sourceProducerPrepare(s *State,sf *sourceProducerSnapshotFunction,as sourcewriterlist.List[silver.Exp],pvef func(silver.Exp)(silver.PartialVerificationError,bool),v *DefaultMainVerifierImpl,analysis *NoopAnalysisInfosT,w *sourceProducerProducesWitness)(*sourceProducerPrepared,bool){
 if !w.known(v)||!sourceSpecificationStateKnown(s)||!sf.known()||!as.Known()||pvef==nil||analysis==nil||analysis.sourceNoop==nil||!sourceNoopAnalysisKnown(analysis,analysis.sourceNoop.witness){return nil,false}
 // Original two independent mutable.ListBuffer() receiver/factories.
 allTlcs,k:=sourceProducerNewListBuffer[silver.Exp](w.listBufferModule,w.listBufferVarargs);if !k{return nil,false}
 allPves,k:=sourceProducerNewListBuffer[silver.PartialVerificationError](w.listBufferModule,w.listBufferVarargs);if !k{return nil,false}
 // Actual outer List.foreach head then callback before tail; selected
 // List family, fitting Vector route still held separately.
 if !sourcewriterlist.Forall(as,func(a silver.Exp)bool{
  inhaling,k:=silver.ScopedSourceProducerWhenInhaling(a);if !k{return false}
  tlcs,k:=silver.ScopedSourceProducerTopLevelConjuncts(inhaling);if !k{return false}
  // Original Seq.fill receiver then actual tlcs.length and independent
  // by-name error callback per occurrence of original (not inhaling) a.
  if !w.seqModule(){return false};n:=tlcs.Len();if int(int32(n))!=n{return false}
  pves,k:=sourcewriterlist.FillQualified(int32(n),func()(silver.PartialVerificationError,bool){p,k:=pvef(a);return p,k&&w.pveKnown(p)});if !k{return false}
  return allTlcs.AddAllList(tlcs)&&allPves.AddAllList(pves)
 }){return nil,false}
 tlcs,k:=allTlcs.Result();if !k{return nil,false}
 // Original concrete DefaultSnapshotSupporter.adaptProduceSnapshotFunction
 // ignores s,as,v and returns exactly same source function. Actual v
 // getter before call; no guessed snapshot creation.
 supporter,k:=v.SnapshotSupporter().(*DefaultSnapshotSupporter);if !k||supporter!=v.sourceBase.snapshot||!supporter.sourceSnapshot.known(supporter){return nil,false}
 adapted:=sf
 // Independent allPves.result after adaptation, before produceTlcs.
 pves,k:=allPves.Result();if !k{return nil,false}
 r:=&sourceProducerPrepared{s:s,v:v,w:w,sf:adapted,as:tlcs,pves:pves,analysis:analysis};r.self=r;return r,true
}
func sourceProducerTlcsEmpty(r *sourceProducerPrepared,q func(*State,*DefaultMainVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
 if r==nil||r.self!=r||!r.w.known(r.v)||!sourceSpecificationStateKnown(r.s)||!r.sf.known()||!r.as.Known()||!r.pves.Known()||q==nil{return nil,false}
 // Original as.isEmpty then Q(s,v); nonempty symbolic production
 // requires separately translated wrappedProduceTlc path.
 if !r.as.IsEmpty()||!r.pves.IsEmpty(){return nil,false}
 return q(r.s,r.v)
}
