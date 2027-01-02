// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Expression.scala selected access, extension and collection
// primary fields, Type.scala selected nullary domain product.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/rt")
func sourcePIExpressionPrimarySlots(n Node)([]any,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 switch x:=n.(type){
 case *PredicateAccess:
   a,k:=sourceProgramPredicateAppArgs(x);if !k{return nil,false}
   args,k:=sourcePISequenceSlot(a);if !k{return nil,false}
   return []any{args,x.PredicateName()},true
 case *PredicateAccessPredicate:
   perm,k:=ScopedSourceAccessPermissionOption(x);if !k{return nil,false}
   return []any{x.loc,perm},true
 case *FieldAccessPredicate:
   perm,k:=ScopedSourceAccessPermissionOption(x);if !k{return nil,false}
   return []any{x.loc,perm},true
 case *ForPerm:
   o,k:=sourceForPermFields(x);if !k{return nil,false}
   return []any{o.vars,o.resource,o.body},true
 case *BackendFuncApp:
   o,k:=sourceBackendAppFields(x);if !k{return nil,false}
   return []any{o.name,o.args},true
 case *DomainFuncApp:
   if sourceTerminationListMapAppMarked(x){if !sourceTerminationListMapAppKnown(x){return nil,false};o:=x.sourceTerminationListMapApp;return []any{o.name,o.args,o.types},true}
   args,types,k:=ScopedSourceDomainAppFields(x);if !k||!args.lowerMarked{return nil,false}
   return []any{x.Funcname(),args.lower,types},true
 case *DomainType:
   if !scopedSourceEmptyDomainTypeKnown(x){return nil,false};o:=x.sourceEmptyDomainType
   return []any{o.name,o.partial},true
 case *Forall,*Exists:
   q:=n.(QuantifiedExp);o,k:=sourceLibraryQuantifierFields(q);if !k{return nil,false}
   vars,k:=sourcePISequenceSlot(o.vars);if !k{return nil,false}
   triggers,k:=sourcePISequenceSlot(o.triggers);if !k{return nil,false}
   return []any{vars,triggers,o.body},true
 case *Trigger:
   if ScopedSourceExplicitTriggerMarked(x){a,k:=ScopedSourceExplicitTriggerTerms(x);if !k{return nil,false};return []any{a},true}
   terms,k:=ScopedSourceLibraryTriggerTerms(x);if !k{return nil,false};return []any{terms},true
 case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:
   o,k:=sourceExplicitCollectionFields(n.(Exp));if !k{return nil,false};return []any{o.elems},true
 case *EmptySeq:return []any{x.ElemTyp()},true
 case *EmptySet:return []any{x.ElemTyp()},true
 case *EmptyMultiset:return []any{x.ElemTyp()},true
 case *EmptyMap:return []any{x.KeyType(),x.ValueType()},true
 case *Asserting:return []any{x.A(),x.Body()},true
 case *Let:
   if _,k:=sourceSilverLetFields(x);!k{return nil,false}
   return []any{x.Variable(),x.Exp(),x.Body()},true
 case *LabelledOld:return []any{x.Exp(),x.OldLabel()},true
 case *FullPerm,*NoPerm,*WildcardPerm,*EpsilonPerm:return nil,true
 }
 return nil,false
}
func sourcePIExpressionListView(v any)(sourcewriterlist.List[any],bool){
 switch x:=v.(type){
 case sourcewriterlist.List[*Trigger]:return sourcewriterlist.CovariantView[*Trigger,any](x)
 }
 return sourcePIStatementListView(v)
}
func sourcePIExpressionVectorView(v any)(sourcewritervec.SourceWriterEffectVector[any],bool){
 switch x:=v.(type){
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:return sourcewritervec.CovariantView[*Trigger,any](x)
 }
 return sourcePIStatementVectorView(v)
}
func sourcePIExpressionSlotMatches(v,raw any)(bool,bool){
 switch x:=v.(type){
 case sourcewriterlist.List[*Trigger]:a,k:=raw.([]*Trigger);return k&&sourceProgramListMatches(x,a),true
 case sourcewritervec.SourceWriterEffectVector[*Trigger]:a,k:=raw.([]*Trigger);return k&&SourceDomainSeqVector(x).matches(a),true
 case ScopedSourceDomainTypeMap0:a,k:=raw.(rt.Map[*TypeVar,Type]);return k&&x.known()&&a==x.native,true
 case *sourceTerminationTypeListMap:a,k:=raw.(rt.Map[*TypeVar,Type]);return k&&sourceTerminationListMapKnown(x)&&a==x.native,true
 }
 return false,false
}
