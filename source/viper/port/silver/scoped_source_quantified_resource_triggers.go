// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original QuantifiedPermissions.resourceTriggers retained linked set
// and actual nested trigger Seq.foreach, not deep collection.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func ScopedSourceSiliconResourceKnown(r Resource)bool{
 switch x:=r.(type){case *Field:return ScopedSourceSiliconQuantifiedFieldKnown(x);case *Predicate:return sourceChopperPredicateKnown(x);case *MagicWand:return sourcePermissionNodeProductAdmitted(x)};return false
}
func ScopedSourceSiliconResourceHash(r Resource)(uint32,bool){
 switch x:=r.(type){case *Field:return sourceTriggerFieldKeyHash(x);case *Predicate:return sourceChopperPredicateHash(x);case *MagicWand:return sourceQPWandHash(x)};return 0,false
}
func ScopedSourceSiliconResourceEqual(a,b Resource)(bool,bool){
 if !ScopedSourceSiliconResourceKnown(a)||!ScopedSourceSiliconResourceKnown(b){return false,false}
 switch x:=a.(type){
 case *Field:y,k:=b.(*Field);if !k{return false,true};return sourceTriggerFieldKeyEqual(x,y)
 case *Predicate:y,k:=b.(*Predicate);if !k{return false,true};return sourceChopperPredicateEqual(x,y)
 case *MagicWand:y,k:=b.(*MagicWand);if !k{return false,true};return sourceQPWandEqual(x,y)
 };return false,false
}
func sourceResourceTriggerResolve(r ResourceAccess,p *Program)(Resource,bool){
 switch x:=r.(type){
 case *FieldAccess:f,k:=ScopedSourceSiliconSnapshotField(x);return f,k
 case *PredicateAccess:pred,k:=sourceSiliconPaWPredicateLookup(p,x);return pred,k
 case *MagicWand:return x,sourcePermissionNodeProductAdmitted(x)
 }
 return nil,false
}
func sourceResourceTriggerForeach[A any](seq SourceDomainSeq[A],f func(A)bool)bool{
 if !seq.known()||f==nil{return false}
 if seq.list.Known(){
  // Original actual List.foreach direct head/callback before tail.
  for t:=seq.list;!t.IsEmpty();t=sourcewriterlist.DropOne(t){if !f(sourcewriterlist.Head(t)){return false}};return true
 }
 // Original fitting Vector.foreach uses its one source slice and
 // actual sequential array payload reads before each callback.
 if seq.vector.Len()>32{return false};for i:=0;i<seq.vector.Len();i++{if !f(seq.vector.At(i)){return false}};return true
}
func sourceResourceTriggerExtract(triggers SourceDomainSeq[*Trigger],p *Program,set *ScopedSourceQuantifiedLinkedSet[Resource])bool{
 return sourceResourceTriggerForeach(triggers,func(t *Trigger)bool{
  exps,k:=sourcePrettyTriggerTerms(t);if !k{return false}
  return sourceResourceTriggerForeach(exps,func(e Exp)bool{
   if !sourcePureFunctionNodeOwned(e){return false}
   r,k:=e.(ResourceAccess);if !k{return true}
   // Original captured collected receiver before actual r.res(program).
   v,k:=sourceResourceTriggerResolve(r,p);return k&&set.add(v)
  })
 })
}
func ScopedSourceSiliconResourceTriggers(root Member,p *Program)(*ScopedSourceQuantifiedLinkedSet[Resource],bool){
 if _,k:=ScopedSourceProgramFieldsOf(p);!k{return nil,false}
 set,k:=sourceNewScopedQuantifiedLinkedSet(ScopedSourceSiliconResourceHash,ScopedSourceSiliconResourceEqual);if !k{return nil,false}
 collect:=func(n Node)bool{
  return sourceProgramPreorder(n,func(x Node)bool{
   var q QuantifiedExp;switch v:=x.(type){case *Forall:q=v;case *Exists:q=v;default:return true}
   // Original Visitor.isDefinedAt then independent case application.
   if _,k:=sourceQuantifiedFieldsTriggerSeq(q);!k{return false}
   triggers,k:=sourceQuantifiedFieldsTriggerSeq(q);return k&&sourceResourceTriggerExtract(triggers,p,set)
  },make(map[Node]bool))
 }
 if !sourceQuantifiedDependencyForeach(root,collect,p){return nil,false};return set,true
}
