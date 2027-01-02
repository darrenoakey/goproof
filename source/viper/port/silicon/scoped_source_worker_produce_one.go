// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Producer.scala106–118,192–202 original actual single-expression
// produce and produceR. Selected positive single Boolean conjunct.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
func sourceWorkerProduceOneSelected(x *ProducerT,s *State,sf *sourceWorkerProducerSnapshotFunction,a silver.Exp,pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerProducesWitness,positive *sourceWorkerProduceBooleanWitness)(VerificationResult,bool){
 if !w.known(v)||!positive.known(x)||!sourceMethodExecutionStateKnown(s)||!sf.known()||!w.pveKnown(pve)||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness)||q==nil{return nil,false}
 // Original actual whenInhaling before snapshot supporter receiver,
 // then independently original topLevelConjuncts argument.
 inhaling,k:=silver.ScopedSourceProducerWhenInhaling(a);if !k{return nil,false}
 snap,k:=v.SnapshotSupporter().(*DefaultSnapshotSupporter);if !k||snap!=v.sourceBase.snapshot||!snap.sourceSnapshot.known(snap){return nil,false}
 _,k=silver.ScopedSourceProducerTopLevelConjuncts(inhaling);if !k{return nil,false}
 // DefaultSnapshotSupporter inherits exact identity adaptation.
 adapted:=sf
 // Original independent produceR topLevelConjuncts and fresh
 // Seq.fill retaining the by-name already evaluated pve.
 tlcs,k:=silver.ScopedSourceProducerTopLevelConjuncts(inhaling);if !k||!w.seqModule(){return nil,false}
 n:=tlcs.Len();if int(int32(n))!=n{return nil,false}
 pves,k:=sourcewriterlist.FillQualified(int32(n),func()(silver.PartialVerificationError,bool){return pve,true});if !k{return nil,false}
 r:=&sourceWorkerProducerPrepared{s:s,v:v,w:w,sf:adapted,as:tlcs,pves:pves,analysis:infos};r.self=r
 return sourceWorkerProducerTlcsSelected(x,r,q,positive)
}
