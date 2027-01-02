// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Selected original Rewritable.withChildren actual structural equality
// on rebuilt source primary Option/List/Tuple2 and PNode fields.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceTerminationStrategyReservedEqual(a,b *PReserved)(bool,bool){
 u,uk:=sourceTerminationStrategySlots(a);v,vk:=sourceTerminationStrategySlots(b)
 if !uk||!vk{return false,false}
 return u[0].(PReservedString)==v[0].(PReservedString),true
}
func sourceTerminationStrategyNodeEqual(a,b PNode)(bool,bool){
 if !sourcePNodeOwned(a)||!sourcePNodeOwned(b){return false,false}
 if a==b{return true,true}
 switch x:=a.(type){
 case *PSeqn:
  y,ok:=b.(*PSeqn);if !ok{return false,false}
  l,lk:=sourcePSeqnFields(x);r,rk:=sourcePSeqnFields(y);if !lk||!rk{return false,false}
  return sourceTerminationStrategyNodeEqual(l.group,r.group)
 case *PGrouped[*PDelimited[PStmt,*ND[rt.Option[*PReserved]]]]:
  y,ok:=b.(*PGrouped[*PDelimited[PStmt,*ND[rt.Option[*PReserved]]]]);if !ok{return false,false}
  same,k:=sourceTerminationStrategyReservedEqual(x.L(),y.L());if !k||!same{return same,k}
  same,k=sourceTerminationStrategyNodeEqual(x.Inner(),y.Inner());if !k||!same{return same,k}
  return sourceTerminationStrategyReservedEqual(x.R(),y.R())
 case *PGrouped[PExp]:
  y,ok:=b.(*PGrouped[PExp]);if !ok{return false,false}
  same,k:=sourceTerminationStrategyReservedEqual(x.L(),y.L());if !k||!same{return same,k}
  same,k=sourceTerminationPExpProductEqual(x.Inner(),y.Inner());if !k||!same{return same,k}
  return sourceTerminationStrategyReservedEqual(x.R(),y.R())
 case *PDelimited[PStmt,*ND[rt.Option[*PReserved]]]:
  y,ok:=b.(*PDelimited[PStmt,*ND[rt.Option[*PReserved]]]);if !ok{return false,false}
  return sourcePDelimitedProductEqual(x,y,func(a,b PStmt)(bool,bool){return sourceTerminationStrategyNodeEqual(a,b)},sourcePSpecNDProductEqual)
 case *PWhile:
  y,ok:=b.(*PWhile);if !ok{return false,false}
  same,k:=sourceTerminationStrategyReservedEqual(x.Keyword(),y.Keyword());if !k||!same{return same,k}
  same,k=sourceTerminationStrategyNodeEqual(x.Cond(),y.Cond());if !k||!same{return same,k}
  same,k=sourcePSpecsProductEqual(x.Invs(),y.Invs(),sourceTerminationPExpProductEqual);if !k||!same{return same,k}
  return sourceTerminationStrategyNodeEqual(x.Body(),y.Body())
 case *PSpecs:y,ok:=b.(*PSpecs);if !ok{return false,false};return sourcePSpecsProductEqual(x,y,sourceTerminationPExpProductEqual)
 case *PSpecification:y,ok:=b.(*PSpecification);if !ok{return false,false};return sourcePSpecificationProductEqual(x,y,sourceTerminationPExpProductEqual)
 case *PDelimited[*PSpecification,*ND[rt.Option[*PReserved]]]:
  y,ok:=b.(*PDelimited[*PSpecification,*ND[rt.Option[*PReserved]]]);if !ok{return false,false}
  return sourcePDelimitedProductEqual(x,y,func(a,b *PSpecification)(bool,bool){return sourcePSpecificationProductEqual(a,b,sourceTerminationPExpProductEqual)},sourcePSpecNDProductEqual)
 case *PDelimited[PExp,*PReserved]:
  y,ok:=b.(*PDelimited[PExp,*PReserved]);if !ok{return false,false}
  return sourcePDelimitedProductEqual(x,y,sourceTerminationPExpProductEqual,sourceTerminationStrategyReservedEqual)
 case *PReserved:y,ok:=b.(*PReserved);if !ok{return false,false};return sourceTerminationStrategyReservedEqual(x,y)
 case PExp:y,ok:=b.(PExp);if !ok{return false,false};return sourceTerminationPExpProductEqual(x,y)
 }
 return false,false
}
func sourceTerminationStrategyPairEqual[T,D any](a,b *sourcePDelimitedPair[T,D],term func(T,T)(bool,bool),delimiter func(D,D)(bool,bool))(bool,bool){
 if a==nil||b==nil{return false,false}
 if a==b{return true,true}
 same,known:=delimiter(a.delimiter,b.delimiter);if !known||!same{return same,known}
 return term(a.term,b.term)
}
func sourceTerminationStrategySlotEqual(a,b any)(bool,bool){
 switch x:=a.(type){
 case PNode:y,k:=b.(PNode);if !k{return false,false};return sourceTerminationStrategyNodeEqual(x,y)
 case PReservedString:y,k:=b.(PReservedString);return k&&x==y,k
 case string:y,k:=b.(string);return k&&x==y,k
 case sourceoption.Option[PStmt]:
  y,k:=b.(sourceoption.Option[PStmt]);if !k{return false,false}
  return sourceParserDomainOptionEqual(x,y,func(a,b PStmt)(bool,bool){return sourceTerminationStrategyNodeEqual(a,b)})
 case sourceoption.Option[*sourcePCallAnnotation]:y,k:=b.(sourceoption.Option[*sourcePCallAnnotation]);if !k||!x.Known()||!y.Known()||!x.IsEmpty()||!y.IsEmpty(){return false,false};return true,true
 case sourceoption.Option[*PSpecification]:
  y,k:=b.(sourceoption.Option[*PSpecification]);if !k{return false,false}
  return sourceParserDomainOptionEqual(x,y,func(a,b *PSpecification)(bool,bool){return sourcePSpecificationProductEqual(a,b,sourceTerminationPExpProductEqual)})
 case sourceoption.Option[PExp]:
  y,k:=b.(sourceoption.Option[PExp]);if !k{return false,false};return sourceParserDomainOptionEqual(x,y,sourceTerminationPExpProductEqual)
 case sourceoption.Option[*ND[rt.Option[*PReserved]]]:
  y,k:=b.(sourceoption.Option[*ND[rt.Option[*PReserved]]]);if !k{return false,false};return sourceParserDomainOptionEqual(x,y,sourcePSpecNDProductEqual)
 case sourceoption.Option[*PReserved]:
  y,k:=b.(sourceoption.Option[*PReserved]);if !k{return false,false};return sourceParserDomainOptionEqual(x,y,sourceTerminationStrategyReservedEqual)
 case sourceoption.Option[*sourcePDecreasesCondition]:
  y,k:=b.(sourceoption.Option[*sourcePDecreasesCondition]);if !k{return false,false}
  return sourceParserDomainOptionEqual(x,y,func(a,b *sourcePDecreasesCondition)(bool,bool){
   if a==nil||b==nil{return false,false};if a==b{return true,true}
   same,k:=sourceTerminationStrategyReservedEqual(a.keyword,b.keyword);if !k||!same{return same,k}
   return sourceTerminationPExpProductEqual(a.exp,b.exp)
  })
 case sourcewriterlist.List[*sourcePDelimitedPair[PStmt,*ND[rt.Option[*PReserved]]]]:
  y,k:=b.(sourcewriterlist.List[*sourcePDelimitedPair[PStmt,*ND[rt.Option[*PReserved]]]]);if !k{return false,false}
  return sourcewriterlist.Equal(x,y,func(a,b *sourcePDelimitedPair[PStmt,*ND[rt.Option[*PReserved]]])(bool,bool){return sourceTerminationStrategyPairEqual(a,b,func(a,b PStmt)(bool,bool){return sourceTerminationStrategyNodeEqual(a,b)},sourcePSpecNDProductEqual)})
 case sourcewriterlist.List[*sourcePDelimitedPair[*PSpecification,*ND[rt.Option[*PReserved]]]]:
  y,k:=b.(sourcewriterlist.List[*sourcePDelimitedPair[*PSpecification,*ND[rt.Option[*PReserved]]]]);if !k{return false,false}
  return sourcewriterlist.Equal(x,y,func(a,b *sourcePDelimitedPair[*PSpecification,*ND[rt.Option[*PReserved]]])(bool,bool){
   return sourceTerminationStrategyPairEqual(a,b,func(a,b *PSpecification)(bool,bool){return sourcePSpecificationProductEqual(a,b,sourceTerminationPExpProductEqual)},sourcePSpecNDProductEqual)
  })
 case sourcewriterlist.List[*sourcePDelimitedPair[PExp,*PReserved]]:
  y,k:=b.(sourcewriterlist.List[*sourcePDelimitedPair[PExp,*PReserved]]);if !k{return false,false}
  return sourcewriterlist.Equal(x,y,func(a,b *sourcePDelimitedPair[PExp,*PReserved])(bool,bool){return sourceTerminationStrategyPairEqual(a,b,sourceTerminationPExpProductEqual,sourceTerminationStrategyReservedEqual)})
 }
 return false,false
}
