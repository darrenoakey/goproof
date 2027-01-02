// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// QuantifiedPermissions.scala247–264 actual List nested cross product.
// Empty nested autoTrigger source generation remains independently held.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
func sourceLibraryQPCrossTrigger(t,s *Trigger)(*Trigger,bool){
 left,known:=ScopedSourceLibraryTriggerTerms(t);if !known{return nil,false}
 right,known:=ScopedSourceLibraryTriggerTerms(s);if !known{return nil,false}
 terms:=sourcewriterlist.Concat(left,right)
 pos:=t.Pos()
 info,known:=sourcePermissionInfoPair(t.Info(),s.Info());if !known{return nil,false}
 errT,known:=sourcePermissionTrafoPair(t.ErrT(),s.ErrT());if !known{return nil,false}
 return ScopedSourceNewLibraryTrigger(terms,pos,info,errT)
}
func sourceLibraryQPNested(q *Forall,fields *scopedSourceLibraryQuantifierOwner,cond Exp,nested *Forall,active map[Exp]bool)(sourcewriterlist.List[*Forall],bool){
 var no sourcewriterlist.List[*Forall]
 matched,known:=sourceQuantifiedPermissionImplies(nested);if !known||matched.IsEmpty(){return no,false}
 pair:=matched.Get();nestedCond,nestedRhs:=pair.implies.Left(),pair.implies.Right()
 if !sourceTriggerPrefixBodyOwner(nestedCond)||!sourceTriggerPrefixBodyOwner(nestedRhs){return no,false}
 original,known:=sourceLibraryQuantifierFields(nested)
 if !known||!original.vars.list.Known()||!original.triggers.list.Known(){return no,false}
 vars:=original.vars.list
 if original.triggers.list.IsEmpty(){
    // Original nested.autoTrigger is independently held for empty source List.
    return no,false
 }
 // Original independent nested.triggers getter on nonempty branch.
 triggerFields,known:=sourceLibraryQuantifierFields(nested);if !known{return no,false}
 combinedTriggers,known:=sourcewriterlist.FlatMapSeq(fields.triggers.list,func(t *Trigger)(sourcewriterlist.List[*Trigger],sourcewritervec.SourceWriterEffectVector[*Trigger],bool){
    result,known:=sourcewriterlist.MapQualified(triggerFields.triggers.list,func(s *Trigger)(*Trigger,bool){return sourceLibraryQPCrossTrigger(t,s)})
    return result,sourcewritervec.SourceWriterEffectVector[*Trigger]{},known
 })
 if !known{return no,false}
 newCond,known:=sourcePermissionAndWithInfo(cond,nestedCond,cond.Pos(),cond.Info(),nestedCond.Info());if !known{return no,false}
 combinedVars:=sourcewriterlist.Concat(fields.vars.list,vars)
 combined:=*fields
 combined.vars=SourceDomainSeqList(combinedVars);combined.triggers=SourceDomainSeqList(combinedTriggers)
 body:=NewImplies(newCond,nestedRhs,nested.Pos(),nested.Info(),nested.ErrT())
 pos:=q.Pos();info,known:=sourcePermissionInfoPair(q.Info(),nested.Info());if !known{return no,false}
 errT,known:=sourcePermissionTrafoPair(q.ErrT(),nested.ErrT());if !known{return no,false}
 result,known:=sourceLibraryQPAttachMeta(&combined,body,pos,info,errT);if !known{return no,false}
 return sourceLibraryQPDoDesugar(result,active)
}
