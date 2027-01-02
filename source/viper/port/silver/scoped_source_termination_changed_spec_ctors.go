// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable.withChildren changed PNode path selected direct
// constructors, actual primary fields and independent position extra list.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceTerminationChangedPosArgs(n PNode,mapped sourcewriterlist.List[any])([]any,bool){
 if !sourcePNodeOwned(n)||!mapped.Known(){return nil,false}
 // Original primary mirror before getExtraVals. Actual direct selected
 // constructor below; native mirror callback not used for construction.
 _=RewritableObj.primaryConstructors(n)
 // Original secondArgList initialized Seq.empty, then HasExtraValList
 // actual Seq(pos).map: original no replacement position (None).
 var second=sourcewriterlist.Nil[any]()
 posOverride:=sourceoption.None[Pos]()
 raw:=n.GetExtraVals();if len(raw)!=1{return nil,false}
 pos,ok:=raw[0].(Pos);if !ok{return nil,false}
 second=sourcewriterlist.Literal[any](pos)
 second=sourcewriterlist.Map(second,func(v any)any{if posOverride.IsDefined(){return posOverride.Get()};return v})
 args:=sourcewriterlist.Concat(mapped,second)
 return args.Values(),true
}
func sourceTerminationChangedDelimited[T,D any](n *PDelimited[T,D],mapped sourcewriterlist.List[any])(*PDelimited[T,D],bool){
 if _,k:=sourcePDelimitedFields(n);!k{return nil,false}
 a,k:=sourceTerminationChangedPosArgs(n,mapped);if !k||len(a)!=4{return nil,false}
 first,aok:=a[0].(sourceoption.Option[T]);inner,bok:=a[1].(sourcewriterlist.List[*sourcePDelimitedPair[T,D]]);end,cok:=a[2].(sourceoption.Option[D]);pos,dok:=a[3].(Pos)
 if !aok||!bok||!cok||!dok||!first.Known()||!inner.Known()||!end.Known(){return nil,false}
 return newSourcePDelimited(first,inner,end,pos),true
}
func sourceTerminationChangedSpecConstructor(n PNode,mapped sourcewriterlist.List[any])(PNode,bool){
 switch x:=n.(type){
 case *PDelimited[PExp,*PReserved]:return sourceTerminationChangedDelimited(x,mapped)
 case *PDelimited[*PSpecification,*ND[rt.Option[*PReserved]]]:return sourceTerminationChangedDelimited(x,mapped)
 case *PDelimited[PStmt,*ND[rt.Option[*PReserved]]]:return sourceTerminationChangedDelimited(x,mapped)
 case *PSeqn:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=2{return nil,false}
  g,ok:=a[0].(*PGrouped[*PDelimited[PStmt,*ND[rt.Option[*PReserved]]]]);pos,pok:=a[1].(Pos)
  if !ok||!pok||!sourcePNodeOwned(g){return nil,false}
  if _,k:=sourcePDelimitedFields(g.Inner());!k{return nil,false}
  return newSourcePSeqn(g,pos),true
 case *PGrouped[*PDelimited[PStmt,*ND[rt.Option[*PReserved]]]]:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=4{return nil,false}
  l,lok:=a[0].(*PReserved);inner,iok:=a[1].(*PDelimited[PStmt,*ND[rt.Option[*PReserved]]]);r,rok:=a[2].(*PReserved);pos,pok:=a[3].(Pos)
  if !lok||!iok||!rok||!pok||!sourcePNodeOwned(l)||l.Rs()!=LBrace||!sourcePNodeOwned(r)||r.Rs()!=RBrace{return nil,false}
  if _,k:=sourcePDelimitedFields(inner);!k{return nil,false}
  return NewPGrouped(l,inner,r,pos),true
 case *PGrouped[PExp]:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=4{return nil,false}
  l,lok:=a[0].(*PReserved);inner,iok:=a[1].(PExp);r,rok:=a[2].(*PReserved);pos,pok:=a[3].(Pos)
  if !lok||!iok||!rok||!pok||!sourcePNodeOwned(l)||l.Rs()!=LParen||!sourcePNodeOwned(r)||r.Rs()!=RParen||!sourcePNodeOwned(inner){return nil,false}
  return NewPGrouped(l,inner,r,pos),true
 case *PWhile:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=5{return nil,false}
  keyword,kok:=a[0].(*PReserved);cond,cok:=a[1].(*PGrouped[PExp]);invs,iok:=a[2].(*PSpecs);body,bok:=a[3].(*PSeqn);pos,pok:=a[4].(Pos)
  if !kok||!cok||!iok||!bok||!pok||!sourcePNodeOwned(keyword)||keyword.Rs()!=WhileObj||!sourcePNodeOwned(cond){return nil,false}
  if _,k:=sourcePSpecsFields(invs);!k{return nil,false};if _,k:=sourcePSeqnFields(body);!k{return nil,false}
  return NewPWhile(keyword,cond,invs,body,pos),true
 case *PSpecs:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=2{return nil,false}
  specs,ok:=a[0].(*PDelimited[*PSpecification,*ND[rt.Option[*PReserved]]]);pos,pok:=a[1].(Pos)
  if !ok||!pok{return nil,false};if _,k:=sourcePDelimitedFields(specs);!k{return nil,false}
  return newSourcePSpecs(specs,pos),true
 case *PSpecification:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=3{return nil,false}
  keyword,ok:=a[0].(*PReserved);e,eok:=a[1].(PExp);pos,pok:=a[2].(Pos)
  if !ok||!eok||!pok||!sourcePSpecReservedKnown(keyword)||!sourcePNodeOwned(e){return nil,false}
  return NewPSpecification(keyword,e,pos),true
 case *PDecreasesTuple:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=3{return nil,false}
  tuple,ok:=a[0].(*PDelimited[PExp,*PReserved]);condition,cok:=a[1].(sourceoption.Option[*sourcePDecreasesCondition]);pos,pok:=a[2].(Pos)
  if !ok||!cok||!pok{return nil,false};return sourceNewPDecreasesTuple(tuple,condition,pos)
 case *PDecreasesWildcard:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=3{return nil,false}
  token,ok:=a[0].(*PReserved);condition,cok:=a[1].(sourceoption.Option[*sourcePDecreasesCondition]);pos,pok:=a[2].(Pos)
  if !ok||!cok||!pok{return nil,false};return sourceNewPDecreasesWildcard(token,condition,pos)
 case *sourcePCallGroup:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=4{return nil,false}
  left,ok:=a[0].(*PReserved);inner,iok:=a[1].(*PDelimited[PExp,*PReserved]);right,rok:=a[2].(*PReserved);pos,pok:=a[3].(Pos)
  if !ok||!iok||!rok||!pok||!sourcePNodeOwned(left)||left.Rs()!=LParen||!sourcePNodeOwned(right)||right.Rs()!=RParen{return nil,false}
  if _,k:=sourcePDelimitedFields(inner);!k{return nil,false}
  return NewPGrouped(left,inner,right,pos),true
 case *PPredicateInstance:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=4{return nil,false}
  marker,ok:=a[0].(*PReserved);id,iok:=a[1].(*PIdnRef);args,aok:=a[2].(*sourcePCallGroup);pos,pok:=a[3].(Pos)
  if !ok||!iok||!aok||!pok{return nil,false};return sourceNewPPredicateInstance(marker,id,args,pos)
 case *PCall:
  a,k:=sourceTerminationChangedPosArgs(x,mapped);if !k||len(a)!=4{return nil,false}
  id,ok:=a[0].(*PIdnRef);args,aok:=a[1].(*sourcePCallGroup);annotation,cok:=a[2].(sourceoption.Option[*sourcePCallAnnotation]);pos,pok:=a[3].(Pos)
  if !ok||!aok||!cok||!pok||!annotation.Known()||!annotation.IsEmpty(){return nil,false}
  return newSourcePCall(id,args,annotation,pos),true
 }
 // Other changed products/HasExtraVars/constructors explicitly held.
 return nil,false
}
