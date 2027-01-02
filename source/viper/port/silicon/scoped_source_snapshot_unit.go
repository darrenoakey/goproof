// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Terms.scala620–622/2184 original terms.Unit SnapshotTerm case object.
package silicon
import("gobra-direct/viper/rt";"gobra-direct/viper/silver";"gobra-direct/viper/deps/scalavalue")
type sourceSnapshotUnitWitness struct{self *sourceSnapshotUnitWitness;sorts *sourceAtomicSortModuleWitness;module func(*UnitObjT)(first,known bool)}
type sourceSnapshotUnitOwner struct{self *UnitObjT;w *sourceSnapshotUnitWitness;sort Sort;stringLazy rt.Lazy[string];stringKnown bool}
func sourceSnapshotUnitKnown(x *UnitObjT)bool{
 if x!=UnitObj||x.Self()!=x||x.sourceUnit==nil||x.sourceNativeUnit{return false};o:=x.sourceUnit
 return o.self==x&&o.w!=nil&&o.w.self==o.w&&o.w.module!=nil&&o.w.sorts!=nil&&o.sort==Snap&&sourceSortKnown(o.sort)
}
func sourceSnapshotUnitAccess(w *sourceSnapshotUnitWitness)(*UnitObjT,bool){
 if w==nil||w.self!=w||w.sorts==nil||w.module==nil{return nil,false}
 x:=UnitObj;first,k:=w.module(x);if !k{return nil,false}
 if first{if x.sourceUnit!=nil||x.sourceNativeUnit{return nil,false};sort,k:=sourceAtomicSort("Snap",w.sorts);if !k{return nil,false};x.sourceUnit=&sourceSnapshotUnitOwner{self:x,w:w,sort:sort}}
 return x,sourceSnapshotUnitKnown(x)&&x.sourceUnit.w==w
}
func sourceSnapshotUnitString(x *UnitObjT)(string,bool){
 if !sourceSnapshotUnitKnown(x){return "",false};o:=x.sourceUnit
 return o.stringLazy.GetQualified(func()(string,bool){o.stringKnown=true;return "_",true},func(v string)bool{return o.stringKnown&&v=="_"})
}
func sourceSnapshotUnitHash(x *UnitObjT)(uint32,bool){if !sourceSnapshotUnitKnown(x){return 0,false};return scalavalue.ScalaCaseClassValueHash("Unit")}
func(x *UnitObjT)requireOrdinarySourceUnit(){if x.sourceUnit!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected snapshot Unit native use held"})};x.sourceNativeUnit=true}
