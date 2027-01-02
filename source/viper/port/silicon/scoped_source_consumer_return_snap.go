// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Consumer.scala138,480 and SnapshotSupporter.scala63–68
// selected positive returned Snap Unit and actual combine/finalize.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceConsumerReturnSnapWitness struct{
 self *sourceConsumerReturnSnapWitness
 supporter *DefaultSnapshotSupporter
 unit *sourceSnapshotUnitWitness
 combine *sourceSnapshotCombineWitness
 someModule func()bool
}
func(w *sourceConsumerReturnSnapWitness)known(x *DefaultSnapshotSupporter)bool{return w!=nil&&w.self==w&&w.supporter==x&&x!=nil&&x.sourceSnapshot.known(x)&&w.unit!=nil&&w.combine.known()&&w.unit.sorts==w.combine.projection.sorts&&w.someModule!=nil}
func sourceConsumerSnapshotOption(v *WorkerVerifierImpl,returnSnap bool,w *sourceConsumerReturnSnapWitness)(sourceoption.Option[Term],bool){
 var no sourceoption.Option[Term]
 if !returnSnap{return sourceoption.None[Term](),true}
 // Original Some receiver before actual snapshotSupporter getter
 // and stable terms.Unit in DefaultSnapshotSupporter.unitSnapshot.
 if w==nil||w.someModule==nil||!w.someModule(){return no,false}
 x,k:=v.SnapshotSupporter().(*DefaultSnapshotSupporter);if !k||x!=v.sourceBase.snapshot||!w.known(x){return no,false}
 unit,k:=sourceSnapshotUnitAccess(w.unit);if !k{return no,false}
 return sourceoption.Some[Term](unit),true
}
func sourceConsumerCombineSnapshot(v *WorkerVerifierImpl,s *State,left,right Term,a silver.Exp,tail sourcewriterlist.List[silver.Exp],w *sourceConsumerReturnSnapWitness)(sourceoption.Option[Term],bool){
 var no sourceoption.Option[Term]
 // Original Some receiver and actual snapshotSupporter receiver
 // demanded by caller before independently repeated tlcs.tail;
 // actual DefaultSnapshotSupporter combines only retained snapshots.
 if w==nil||!w.known(w.supporter)||!sourceMethodExecutionStateKnown(s)||!tail.Known(){return no,false}
 combined,k:=sourceSnapshotCombineApply(left,right,w.combine);if !k{return no,false}
 _,_=a,v
 return sourceoption.Some[Term](combined),true
}
