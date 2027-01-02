// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// SnapshotSupporter.scala70 original by-name emptySnapshotConstraint.
package silicon
import "gobra-direct/viper/deps/sourceoption"
type sourceSnapshotEmptyConstraintWitness struct{
 self *sourceSnapshotEmptyConstraintWitness
 supporter *DefaultSnapshotSupporter
 someModule func()bool
 unit *sourceSnapshotUnitWitness
 equals *sourceEqualsEffects
}
func(w *sourceSnapshotEmptyConstraintWitness)known(x *DefaultSnapshotSupporter)bool{return w!=nil&&w.self==w&&w.supporter==x&&x!=nil&&x.sourceSnapshot.known(x)&&w.someModule!=nil&&w.unit!=nil&&w.equals.known()&&w.unit.sorts==w.equals.bools.sorts}
func sourceSnapshotEmptyConstraint(x *DefaultSnapshotSupporter,snap func()(Term,bool),w *sourceSnapshotEmptyConstraintWitness)(sourceoption.Option[Term],bool){
 var no sourceoption.Option[Term]
 if !w.known(x)||snap==nil||!w.someModule(){return no,false}
 // Original Some receiver before by-name snap and stable Unit operand;
 // Term.=== then independent actual Equals module and selected apply.
 t,k:=snap();if !k||!sourceSnapshotProjectionInputKnown(t){return no,false}
 unit,k:=sourceSnapshotUnitAccess(w.unit);if !k{return no,false}
 m,k:=sourceEqualsModule(w.equals);if !k{return no,false}
 var eq Term
 if v,ok:=t.(*Var);ok{eq,k=sourceEqualsApplyVarUnit(m,v,unit,w.equals)}else{eq,k=sourceEqualsApplySnapshot(m,t,unit,w.equals)}
 if !k{return no,false};return sourceoption.Some(eq),true
}
