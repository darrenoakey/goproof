// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Terms.scala2186–2199 actual selected Combine of retained Snap
// projection operands, original separate tuple and conversion demands.
package silicon
import "gobra-direct/viper/rt"
type sourceSnapshotCombineWitness struct{self *sourceSnapshotCombineWitness;projection *sourceSnapshotProjectionWitness}
func(w *sourceSnapshotCombineWitness)known()bool{return w!=nil&&w.self==w&&w.projection.known()}
type sourceSnapshotCombineOwner struct{self *Combine;w *sourceSnapshotCombineWitness;members *sourceBuiltinEqualsMembers;sort Sort;stringKnown bool}
func sourceSnapshotCombineInputKnown(t Term)bool{
 switch x:=t.(type){case *UnitObjT:return sourceSnapshotUnitKnown(x);case *Combine:return sourceSnapshotCombineKnown(x)}
 return sourceSnapshotProjectionInputKnown(t)
}
func sourceSnapshotCombineKnown(x *Combine)bool{
 if x==nil||x.Self()!=x||x.sourceCombine==nil{return false};o:=x.sourceCombine
 return o.self==x&&o.w.known()&&o.members!=nil&&o.members.left==x.p0&&o.members.right==x.p1&&x.CondFlyweight.self==x&&x.CondFlyweight.equalityDefiningMembers==o.members&&o.sort==Snap&&sourceAtomicSortKnown(o.sort)&&x.p0!=x&&x.p1!=x&&sourceSnapshotCombineInputKnown(x.p0)&&sourceSnapshotCombineInputKnown(x.p1)
}
func sourceSnapshotCombineOp(x *Combine)(string,bool){if !sourceSnapshotCombineKnown(x){return "",false};name,k:=x.sourceCombine.w.projection.simpleName(x);return name,k&&name=="Combine"}
func sourceSnapshotCombineString(x *Combine)(string,bool){
 if !sourceSnapshotCombineKnown(x){return "",false};o:=x.sourceCombine
 return x.toString.GetQualified(func()(string,bool){l,k:=sourceSelectedTermString(x.p0);if !k{return "",false};r,k:=sourceSelectedTermString(x.p1);if !k{return "",false};o.stringKnown=true;return "("+l+", "+r+")",true},func(string)bool{return o.stringKnown})
}
func sourceSnapshotCombineApply(left,right Term,w *sourceSnapshotCombineWitness)(*Combine,bool){
 if !w.known()||!sourceSnapshotCombineInputKnown(left)||!sourceSnapshotCombineInputKnown(right){return nil,false}
 effects:=w.projection
 // Original companion/pool and primary fresh pair, then independent
 // _1.convert(Snap) and _2.convert(Snap), each actual SortWrapper.
 if !sourceSelectedFactoryModule(CombineObj,effects.factory){return nil,false}
 input:=&sourceBuiltinEqualsMembers{left,right}
 snap,k:=sourceAtomicSort("Snap",effects.sorts);if !k{return nil,false}
 l,k:=sourceTermConvertIdentity(input.left,snap,effects.factory);if !k{return nil,false}
 snap,k=sourceAtomicSort("Snap",effects.sorts);if !k{return nil,false}
 r,k:=sourceTermConvertIdentity(input.right,snap,effects.factory);if !k{return nil,false}
 // Original independent createIfNonExistent binary pair and
 // false flyweight before actual new concrete Combine.
 pair:=&sourceBuiltinEqualsMembers{l,r};fly,k:=effects.factory.useFlyweight();if !k||fly{return nil,false}
 x:=&Combine{p0:pair.left,p1:pair.right};x.InitSelf(x)
 sort,k:=sourceAtomicSort("Snap",effects.sorts);if !k{return nil,false}
 members:=&sourceBuiltinEqualsMembers{x.p0,x.p1};x.initCF(x,members)
 for _,operand:=range []Term{x.p0,x.p1}{
  // Actual original utils.assertSort independent receiver and Snap,
  // Predef.assert receiver before operand.sort==Snap. Labels by-name.
  if !effects.utilsModule(){return nil,false};snap,k:=sourceAtomicSort("Snap",effects.sorts);if !k||!effects.assertPredef(){return nil,false}
  same,k:=sourceSortEqual(operand.Sort(),snap);if !k||!same{return nil,false}
 }
 x.sourceCombine=&sourceSnapshotCombineOwner{self:x,w:w,members:members,sort:sort}
 return x,sourceSnapshotCombineKnown(x)
}
func(o *CombineObjT)requireOrdinaryCombine(){sourceSelectedFactoryNativeGuard(o.sourceModule);o.sourceNativeCombine=true}
func(o *CombineObjT)Unapply(x *Combine)rt.Option[rt.Tuple2[Term,Term]]{o.requireOrdinaryCombine();sourceTermNativeGuard(x);return o.condFlyweightFactoryBase.Unapply(x)}
