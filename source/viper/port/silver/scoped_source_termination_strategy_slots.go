// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable children lazy productIterator.toSeq and actual
// PSpecs/PSpecification/PDelimited/PDecreases first-list products.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceTerminationDelimitedSlots[T,D any](x *PDelimited[T,D])([]any,bool){
 o,k:=sourcePDelimitedFields(x);if !k{return nil,false}
 return []any{o.first,o.inner,o.end},true
}
func sourceTerminationStrategySlots(n PNode)([]any,bool){
 if !sourcePNodeOwned(n){return nil,false}
 switch x:=n.(type){
 case *PSeqn:o,k:=sourcePSeqnFields(x);if !k{return nil,false};return []any{o.group},true
 case *PGrouped[*PDelimited[PStmt,*ND[rt.Option[*PReserved]]]]:
  if !sourcePNodeOwned(x.L())||x.L().Rs()!=LBrace||!sourcePNodeOwned(x.R())||x.R().Rs()!=RBrace{return nil,false}
  if _,k:=sourcePDelimitedFields(x.Inner());!k{return nil,false}
  return []any{x.L(),x.Inner(),x.R()},true
 case *PGrouped[PExp]:
  if !sourcePNodeOwned(x.L())||x.L().Rs()!=LParen||!sourcePNodeOwned(x.R())||x.R().Rs()!=RParen||!sourcePNodeOwned(x.Inner()){return nil,false}
  return []any{x.L(),x.Inner(),x.R()},true
 case *PDelimited[PStmt,*ND[rt.Option[*PReserved]]]:return sourceTerminationDelimitedSlots(x)
 case *PWhile:
  if !sourcePNodeOwned(x.Keyword())||x.Keyword().Rs()!=WhileObj||!sourcePNodeOwned(x.Cond()){return nil,false}
  if _,k:=sourcePSpecsFields(x.Invs());!k{return nil,false};if _,k:=sourcePSeqnFields(x.Body());!k{return nil,false}
  return []any{x.Keyword(),x.Cond(),x.Invs(),x.Body()},true
 case *PAssert:
  if !sourcePNodeOwned(x.Assert())||x.Assert().Rs()!=AssertObj||!sourcePNodeOwned(x.E()){return nil,false}
  return []any{x.Assert(),x.E()},true
 case *PAssume:
  if !sourcePNodeOwned(x.Assume())||x.Assume().Rs()!=AssumeObj||!sourcePNodeOwned(x.E()){return nil,false}
  return []any{x.Assume(),x.E()},true
 case *PInhale:
  if !sourcePNodeOwned(x.Inhale())||x.Inhale().Rs()!=InhaleObj||!sourcePNodeOwned(x.E()){return nil,false}
  return []any{x.Inhale(),x.E()},true
 case *PExhale:
  if !sourcePNodeOwned(x.Exhale())||x.Exhale().Rs()!=ExhaleObj||!sourcePNodeOwned(x.E()){return nil,false}
  return []any{x.Exhale(),x.E()},true
 case *PPredicateInstance:
  o,k:=sourcePPredicateInstanceFields(x);if !k{return nil,false}
  return []any{o.marker,o.id,o.args},true
 case *PCall:
  o,k:=sourcePCallFields(x);if !k||!o.annotation.IsEmpty(){return nil,false}
  return []any{o.id,o.args,o.annotation},true
 case *sourcePCallGroup:
  if !sourcePNodeOwned(x.L())||x.L().Rs()!=LParen||!sourcePNodeOwned(x.R())||x.R().Rs()!=RParen{return nil,false}
  if _,k:=sourcePDelimitedFields(x.Inner());!k{return nil,false}
  return []any{x.L(),x.Inner(),x.R()},true
 case *PSpecs:o,k:=sourcePSpecsFields(x);if !k{return nil,false};return []any{o.specs},true
 case *PSpecification:
  if !sourcePSpecReservedKnown(x.K())||!sourcePNodeOwned(x.E()){return nil,false};return []any{x.K(),x.E()},true
 case *PDelimited[*PSpecification,*ND[rt.Option[*PReserved]]]:return sourceTerminationDelimitedSlots(x)
 case *PDelimited[PExp,*PReserved]:return sourceTerminationDelimitedSlots(x)
 case *PDecreasesTuple:o,k:=sourcePDecreasesFields(x);if !k{return nil,false};return []any{o.tuple,o.condition},true
 case *PDecreasesWildcard:o,k:=sourcePDecreasesFields(x);if !k||o.token.Rs()!=PWildcardSym{return nil,false};return []any{o.token,o.condition},true
 case *PDecreasesStar:o,k:=sourcePDecreasesFields(x);if !k{return nil,false};return []any{o.token},true
 case *PReserved:
  switch x.Rs(){case Requires,Ensures,Invariant,PDecreasesKeyword,Semi,True,False,Null,ResultObj,PIfKeyword,PWildcardSym,StarObj,Comma,PMarkerSymbol,LBrace,RBrace,LParen,RParen,WhileObj,AssertObj,AssumeObj,InhaleObj,ExhaleObj:return []any{x.Rs()},true}
 case *PBoolLit:
  if _,k:=sourceTerminationPExpClass(x);!k{return nil,false};return []any{x.Keyword()},true
 case *PNullLit:
  if _,k:=sourceTerminationPExpClass(x);!k{return nil,false};return []any{x.Keyword()},true
 case *PResultLit:
  if _,k:=sourceTerminationPExpClass(x);!k{return nil,false};return []any{x.Result()},true
 case *PIdnUseExp:
  if _,k:=sourceTerminationPExpClass(x);!k{return nil,false};return []any{x.Idnref()},true
 case *PIdnRef:
  if _,k:=sourceIdnUseFields(x);!k{return nil,false};return []any{x.Name()},true
 case *PVersionedIdnUseExp:
  if _,k:=sourceTerminationPExpClass(x);!k{return nil,false};return []any{x.Name(),x.Version(),x.Separator()},true
 }
 return nil,false
}
func sourceTerminationPairListMatches[T,D any](v sourcewriterlist.List[*sourcePDelimitedPair[T,D]],raw []rt.Tuple2[D,T])bool{
 if !v.Known()||v.Len()!=len(raw){return false}
 i:=0;known:=true
 v.Each(func(x *sourcePDelimitedPair[T,D]){if x==nil||!sourcePDelimitedRef(x.term,raw[i].F2)||!sourcePDelimitedRef(x.delimiter,raw[i].F1){known=false};i++})
 return known
}
func sourceTerminationStrategySlotMatches(v,native any)bool{
 switch x:=v.(type){
 case PNode:y,ok:=native.(PNode);return ok&&sourcePDelimitedRef(x,y)
 case PReservedString:y,ok:=native.(PReservedString);return ok&&x==y
 case string:y,ok:=native.(string);return ok&&x==y
 case sourceoption.Option[PStmt]:y,ok:=native.(rt.Option[PStmt]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourceoption.Option[*sourcePCallAnnotation]:y,ok:=native.(rt.Option[rt.Tuple2[*PReserved,PType]]);return ok&&x.Known()&&x.IsEmpty()&&y.IsEmpty()
 case sourceoption.Option[*PSpecification]:y,ok:=native.(rt.Option[*PSpecification]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourceoption.Option[PExp]:y,ok:=native.(rt.Option[PExp]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourceoption.Option[*ND[rt.Option[*PReserved]]]:y,ok:=native.(rt.Option[*ND[rt.Option[*PReserved]]]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourceoption.Option[*PReserved]:y,ok:=native.(rt.Option[*PReserved]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourcewriterlist.List[*sourcePDelimitedPair[PStmt,*ND[rt.Option[*PReserved]]]]:
  y,ok:=native.([]rt.Tuple2[*ND[rt.Option[*PReserved]],PStmt]);return ok&&sourceTerminationPairListMatches(x,y)
 case sourcewriterlist.List[*sourcePDelimitedPair[*PSpecification,*ND[rt.Option[*PReserved]]]]:
  y,ok:=native.([]rt.Tuple2[*ND[rt.Option[*PReserved]],*PSpecification]);return ok&&sourceTerminationPairListMatches(x,y)
 case sourcewriterlist.List[*sourcePDelimitedPair[PExp,*PReserved]]:
  y,ok:=native.([]rt.Tuple2[*PReserved,PExp]);return ok&&sourceTerminationPairListMatches(x,y)
 case sourceoption.Option[*sourcePDecreasesCondition]:
  y,ok:=native.(rt.Option[rt.Tuple2[*PReserved,PExp]])
  if !ok||!sourcePDecreasesConditionKnown(x)||x.IsDefined()!=y.IsDefined(){return false}
  if x.IsEmpty(){return true};a,b:=x.Get(),y.Get();return a.keyword==b.F1&&a.exp==b.F2
 }
 return false
}
func sourceTerminationStrategySlotSame(a,b any)(bool,bool){
 switch x:=a.(type){
 case PNode:y,k:=b.(PNode);return k&&sourcePDelimitedRef(x,y),k
 case PReservedString:y,k:=b.(PReservedString);return k&&x==y,k
 case string:y,k:=b.(string);return k&&x==y,k
 case sourceoption.Option[PStmt]:y,k:=b.(sourceoption.Option[PStmt]);return k&&x.Known()&&y.Known()&&sourceoption.Same(x,y),k&&x.Known()&&y.Known()
 case sourceoption.Option[*sourcePCallAnnotation]:y,k:=b.(sourceoption.Option[*sourcePCallAnnotation]);return k&&x.Known()&&y.Known()&&sourceoption.Same(x,y),k&&x.Known()&&y.Known()
 case sourceoption.Option[*PSpecification]:y,k:=b.(sourceoption.Option[*PSpecification]);return k&&x.Known()&&y.Known()&&sourceoption.Same(x,y),k&&x.Known()&&y.Known()
 case sourceoption.Option[PExp]:y,k:=b.(sourceoption.Option[PExp]);return k&&x.Known()&&y.Known()&&sourceoption.Same(x,y),k&&x.Known()&&y.Known()
 case sourceoption.Option[*ND[rt.Option[*PReserved]]]:y,k:=b.(sourceoption.Option[*ND[rt.Option[*PReserved]]]);return k&&x.Known()&&y.Known()&&sourceoption.Same(x,y),k&&x.Known()&&y.Known()
 case sourceoption.Option[*PReserved]:y,k:=b.(sourceoption.Option[*PReserved]);return k&&x.Known()&&y.Known()&&sourceoption.Same(x,y),k&&x.Known()&&y.Known()
 case sourceoption.Option[*sourcePDecreasesCondition]:y,k:=b.(sourceoption.Option[*sourcePDecreasesCondition]);return k&&x.Known()&&y.Known()&&sourceoption.Same(x,y),k&&x.Known()&&y.Known()
 case sourcewriterlist.List[*sourcePDelimitedPair[PStmt,*ND[rt.Option[*PReserved]]]]:
  y,k:=b.(sourcewriterlist.List[*sourcePDelimitedPair[PStmt,*ND[rt.Option[*PReserved]]]]);if !k{return false,false};return sourcewriterlist.Same(x,y)
 case sourcewriterlist.List[*sourcePDelimitedPair[*PSpecification,*ND[rt.Option[*PReserved]]]]:
  y,k:=b.(sourcewriterlist.List[*sourcePDelimitedPair[*PSpecification,*ND[rt.Option[*PReserved]]]]);if !k{return false,false};return sourcewriterlist.Same(x,y)
 case sourcewriterlist.List[*sourcePDelimitedPair[PExp,*PReserved]]:
  y,k:=b.(sourcewriterlist.List[*sourcePDelimitedPair[PExp,*PReserved]]);if !k{return false,false};return sourcewriterlist.Same(x,y)
 }
 return false,false
}
func sourceTerminationStrategyChildren(n PNode)(sourcewriterlist.List[any],bool){
 var no sourcewriterlist.List[any]
 slots,known:=sourceTerminationStrategySlots(n);if !known{return no,false}
 b:=n.pnodeBase()
 _,known=b.children.GetQualified(func()([]any,bool){
  i:=0
  list,known:=sourcewriterlist.FromIteratorQualified(func()(any,bool,bool){
   if i==len(slots){return nil,false,true};v:=slots[i];i++;return v,true,true
  });if !known{return nil,false}
  b.sourceTerminationChildren=list
  return n.ProductElements(),true
 },func(raw []any)bool{
  list:=b.sourceTerminationChildren
  if !list.Known()||list.Len()!=len(slots)||len(raw)!=len(slots){return false}
  i:=0;known:=true
  list.Each(func(v any){same,k:=sourceTerminationStrategySlotSame(v,slots[i]);if !k||!same||!sourceTerminationStrategySlotMatches(v,raw[i]){known=false};i++})
  return known
 })
 if !known{return no,false};return b.sourceTerminationChildren,true
}
