// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Expression.scala655–698 and Silicon Utils.scala210–245
// selected standard trigger generation succeeded branch.
package silver
func sourceSiliconLibraryAutoTrigger(q QuantifiedExp)(QuantifiedExp,bool){
 o,k:=sourceLibraryQuantifierFields(q);if !k{return nil,false}
 // Original existing triggers nonempty returns this in same Lazy;
 // empty library owner source generation held, not inferred.
 if o.triggers.list.Known(){if o.triggers.list.IsEmpty(){return nil,false}}else if o.triggers.vector.Len()==0{return nil,false}
 switch x:=q.(type){
 case *Forall:v,k:=x.autoTrigger.GetQualified(func()(*Forall,bool){return x,true},func(v *Forall)bool{return v==x});return v,k
 case *Exists:v,k:=x.autoTrigger.GetQualified(func()(*Exists,bool){return x,true},func(v *Exists)bool{return v==x});return v,k
 }
 return nil,false
}
func sourceSiliconQuantifierAutoTriggerDemand(q QuantifiedExp)(QuantifiedExp,bool){
 if ScopedSourceLibraryQuantifierMarked(q){return sourceSiliconLibraryAutoTrigger(q)}
 return ScopedSourceLowerQuantifierAutoTrigger(q)
}
func sourceSiliconQuantifierTriggersNonEmpty(q QuantifiedExp)(bool,bool){
 if ScopedSourceLibraryQuantifierMarked(q){
  o,k:=sourceLibraryQuantifierFields(q);if !k{return false,false}
  if o.triggers.list.Known(){return !o.triggers.list.IsEmpty(),true}
  return o.triggers.vector.Len()!=0,true
 }
 fields,k:=scopedSourceLowerQuantifierFields(q);if !k{return false,false}
 if fields.listMarked{return fields.triggers!=nil,true}
 return fields.vector.lower.Len()!=0,true
}
func ScopedSourceSiliconStandardAutoTrigger(q QuantifiedExp)(QuantifiedExp,bool){
 // Original q.autoTrigger actual argument demand before Utils.autoTrigger
 // body, then independent matched Forall/Exists trigger receiver.
 result,k:=sourceSiliconQuantifierAutoTriggerDemand(q);if !k{return nil,false}
 switch result.(type){case *Forall,*Exists:default:return nil,false}
 nonempty,k:=sourceSiliconQuantifierTriggersNonEmpty(result);if !k||!nonempty{return nil,false} // original advanced trigger fallback held
 return result,true
}
