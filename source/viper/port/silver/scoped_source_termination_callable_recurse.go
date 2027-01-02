// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Strategy.scala440–447 actual selected callable recurseFunc
// Some(List(pres,posts[,body])) then SetFactory and source children.map.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTerminationCallableOption(v any)(sourceoption.Option[any],bool,bool){
 var no sourceoption.Option[any]
 switch x:=v.(type){
 case sourceoption.Option[*PBracedExp]:o,k:=sourceoption.CovariantView[*PBracedExp,any](x);return o,true,k
 case sourceoption.Option[*PMethodReturns]:o,k:=sourceoption.CovariantView[*PMethodReturns,any](x);return o,true,k
 case sourceoption.Option[*PSeqn]:o,k:=sourceoption.CovariantView[*PSeqn,any](x);return o,true,k
 }
 return no,false,true
}
func sourceTerminationCallableSlotEqual(a,b any)(bool,bool){
 ao,ais,ak:=sourceTerminationCallableOption(a);bo,bis,bk:=sourceTerminationCallableOption(b)
 if !ak||!bk{return false,false}
 if ais||bis{
  if !ais||!bis{return false,true}
  if sourceoption.Same(ao,bo){return true,true}
  if ao.IsEmpty()||bo.IsEmpty(){return false,true}
  x,xok:=ao.Get().(PNode);y,yok:=bo.Get().(PNode)
  if !xok||!yok||!sourcePNodeOwned(x)||!sourcePNodeOwned(y){return false,false}
  if x==y{return true,true}
  // Different actual Option payload classes have unequal products;
  // distinct same-class braced/seqn/return products held.
  switch x.(type){
  case *PBracedExp:_,same:=y.(*PBracedExp);if !same{return false,true}
  case *PSeqn:other,same:=y.(*PSeqn);if !same{return false,true};return sourceTerminationStrategyNodeEqual(x.(*PSeqn),other)
  case *PMethodReturns:_,same:=y.(*PMethodReturns);if !same{return false,true}
  }
  return false,false
 }
 switch x:=a.(type){
 case sourcewriterlist.List[*PAnnotation]:
  y,ok:=b.(sourcewriterlist.List[*PAnnotation]);if !ok{return false,true}
  same,known:=sourcewriterlist.Same(x,y);if !known||!same{return false,false};return true,true
 case *PSpecs:
  y,ok:=b.(*PSpecs);if !ok{return false,true}
  return sourcePSpecsProductEqual(x,y,sourceTerminationPExpProductEqual)
 case PNode:
  y,ok:=b.(PNode);if !ok{return false,true}
  if !sourcePNodeOwned(x)||!sourcePNodeOwned(y){return false,false}
  if x==y{return true,true}
  if _,specs:=y.(*PSpecs);specs{return false,true}
  return false,false
 }
 return false,false
}
func sourceTerminationCallableSlotSame(a,b any)(bool,bool){
 ao,ais,ak:=sourceTerminationCallableOption(a);bo,bis,bk:=sourceTerminationCallableOption(b)
 if !ak||!bk{return false,false}
 if ais||bis{return ais&&bis&&sourceoption.Same(ao,bo),true}
 switch x:=a.(type){
 case sourcewriterlist.List[*PAnnotation]:y,ok:=b.(sourcewriterlist.List[*PAnnotation]);if !ok{return false,true};return sourcewriterlist.Same(x,y)
 case PNode:y,ok:=b.(PNode);if !ok{return false,true};return x==y,sourcePNodeOwned(x)&&sourcePNodeOwned(y)
 }
 return false,false
}
func sourceTerminationCallableAllowed(rec sourceoption.Option[sourcewriterlist.List[any]])(scalachamp.Set[any],bool){
 var no scalachamp.Set[any]
 if !rec.Known()||rec.IsEmpty()||!rec.Get().Known()||rec.Get().Len()<2||rec.Get().Len()>3{return no,false}
 ops,known:=scalachamp.NewOps(func(any)(uint32,bool){return 0,false},sourceTerminationCallableSlotEqual,sourceTerminationCallableSlotSame);if !known{return no,false}
 builder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{return no,false}
 for rem:=rec.Get();!rem.IsEmpty();rem=sourcewriterlist.DropOne(rem){
  if !builder.Add(sourcewriterlist.Head(rem)){return no,false}
 }
 return builder.Result(),true
}
func sourceTerminationRewriteCallableUnchanged(n PMember,rec sourceoption.Option[sourcewriterlist.List[any]],rewrite func(any)(any,bool))(PMember,bool){
 if rewrite==nil{return nil,false}
 switch n.(type){case *PFunction,*PMethod:default:return nil,false}
 // Original recurseFunc.lift(...).fold then actual selected Set builder.
 allowed,known:=sourceTerminationCallableAllowed(rec);if !known{return nil,false}
 children,known:=sourceSkippedPMemberChildren(n);if !known{return nil,false}
 mapped,known:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){
  allowed,known:=allowed.Contains(v);if !known{return nil,false}
  if allowed{return rewrite(v)}
  return v,true
 });if !known{return nil,false}
 original,known:=sourceSkippedPMemberChildren(n);if !known{return nil,false}
 same,known:=sourcewriterlist.Equal(original,mapped,sourceTerminationCallableSlotEqual)
 if !known{return nil,false}
 if !same{return sourceTerminationChangedCallableConstructor(n,mapped)}
 return n,true
}
