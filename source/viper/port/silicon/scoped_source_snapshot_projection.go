// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Terms.scala2184,2201–2230 actual selected First/Second projection
// of existing source Snap Var or another selected projection.
package silicon
import "gobra-direct/viper/rt"
type sourceSnapshotProjectionWitness struct{
 self *sourceSnapshotProjectionWitness
 factory *sourceSelectedFactoryWitness
 sorts *sourceAtomicSortModuleWitness
 nonCombine func(Term)(bool,bool)
 utilsModule,assertPredef func()bool
 simpleName func(Term)(string,bool)
}
func(w *sourceSnapshotProjectionWitness)known()bool{return w!=nil&&w.self==w&&w.factory.known()&&w.sorts!=nil&&w.nonCombine!=nil&&w.utilsModule!=nil&&w.assertPredef!=nil&&w.simpleName!=nil}
type sourceSnapshotProjectionOwner struct{self Term;w *sourceSnapshotProjectionWitness;kind string;p Term;sort Sort;stringKnown bool}
func sourceSnapshotProjectionFields(t Term)(*sourceSnapshotProjectionOwner,*CondFlyweight,bool){
 var o *sourceSnapshotProjectionOwner;var c *CondFlyweight;var p Term;var kind string
 switch x:=t.(type){case *First:if x==nil||x.Self()!=x{return nil,nil,false};o,c,p,kind=x.sourceProjection,&x.CondFlyweight,x.p,"First";case *Second:if x==nil||x.Self()!=x{return nil,nil,false};o,c,p,kind=x.sourceProjection,&x.CondFlyweight,x.p,"Second";default:return nil,nil,false}
 if o==nil||o.self!=t||!o.w.known()||o.kind!=kind||o.p!=p||c.self!=t||c.equalityDefiningMembers!=p||o.sort!=Snap||!sourceAtomicSortKnown(o.sort){return nil,nil,false}
 if p==t||!sourceSnapshotProjectionInputKnown(p){return nil,nil,false}
 return o,c,true
}
func sourceSnapshotProjectionKnown(t Term)bool{_,_,k:=sourceSnapshotProjectionFields(t);return k}
func sourceSnapshotProjectionInputKnown(t Term)bool{
 switch x:=t.(type){case *Var:return sourceVarKnown(x)&&x.sourceVar.members.sort==Snap;case *First,*Second:return sourceSnapshotProjectionKnown(t)};return false
}
func sourceSnapshotProjectionOp(t Term)(string,bool){
 o,_,k:=sourceSnapshotProjectionFields(t);if !k{return "",false}
 name,k:=o.w.simpleName(t);if !k||name!=o.kind{return "",false};return name+":",true
}
func sourceSnapshotProjectionString(t Term)(string,bool){
 o,c,k:=sourceSnapshotProjectionFields(t);if !k{return "",false}
 return c.toString.GetQualified(func()(string,bool){
  // Original UnaryOp toString op getter before retained p argument,
  // then original interpolated p.toString.
  op,k:=sourceSnapshotProjectionOp(t);if !k{return "",false}
  p,k:=sourceSelectedTermString(o.p);if !k{return "",false}
  o.stringKnown=true;return op+"("+p+")",true
 },func(string)bool{return o.stringKnown})
}
func sourceSnapshotProjectionApply(first bool,p Term,w *sourceSnapshotProjectionWitness)(Term,bool){
 if !w.known()||!sourceSnapshotProjectionInputKnown(p){return nil,false}
 var module any=SecondObj;kind:="Second";if first{module=FirstObj;kind="First"}
 if !sourceSelectedFactoryModule(module,w.factory){return nil,false}
 // Original actual Combine extractor known nonmatch, retained term
 // passed directly into createIfNonExistent and false flyweight branch.
 matched,k:=w.nonCombine(p);if !k||matched{return nil,false}
 fly,k:=w.factory.useFlyweight();if !k||fly{return nil,false}
 var value Term;var cf *CondFlyweight
 if first{x:=&First{p:p};x.InitSelf(x);value=x;cf=&x.CondFlyweight}else{x:=&Second{p:p};x.InitSelf(x);value=x;cf=&x.CondFlyweight}
 // Original SnapshotTerm eager Snap before CF UnaryOp defining p.
 sort,k:=sourceAtomicSort("Snap",w.sorts);if !k{return nil,false}
 cf.initCF(value,p)
 // Actual utils.assertSort receiver, argument stable Snap then
 // original Predef.assert receiver and t.sort == s.
 if !w.utilsModule(){return nil,false};snap,k:=sourceAtomicSort("Snap",w.sorts);if !k||!w.assertPredef(){return nil,false}
 same,k:=sourceSortEqual(p.Sort(),snap);if !k||!same{return nil,false}
 o:=&sourceSnapshotProjectionOwner{self:value,w:w,kind:kind,p:p,sort:sort}
 switch x:=value.(type){case *First:x.sourceProjection=o;case *Second:x.sourceProjection=o}
 return value,sourceSnapshotProjectionKnown(value)
}
func(o *FirstObjT)requireOrdinaryProjection(){sourceSelectedFactoryNativeGuard(o.sourceModule);o.sourceNativeProjection=true}
func(o *SecondObjT)requireOrdinaryProjection(){sourceSelectedFactoryNativeGuard(o.sourceModule);o.sourceNativeProjection=true}
func(o *FirstObjT)Unapply(x *First)rt.Option[Term]{o.requireOrdinaryProjection();sourceTermNativeGuard(x);return o.condFlyweightFactoryBase.Unapply(x)}
func(o *SecondObjT)Unapply(x *Second)rt.Option[Term]{o.requireOrdinaryProjection();sourceTermNativeGuard(x);return o.condFlyweightFactoryBase.Unapply(x)}
