// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable.withChildren first-list structural equality;
// selected cross producer owner Function/Method same source case class.
package silver
import("reflect";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationOptionNodeView(v any)(sourceoption.Option[Node],bool){
 switch x:=v.(type){
 case sourceoption.Option[Exp]:return sourceoption.CovariantView[Exp,Node](x)
 case sourceoption.Option[*Seqn]:return sourceoption.CovariantView[*Seqn,Node](x)
 }
 return sourceoption.Option[Node]{},false
}
func sourceTerminationProductKnown(n Node)bool{
 if _,k:=sourceTerminationPrimarySlots(n);k{return true}
 return sourceProgramScopeProductAdmitted(n)
}
func sourceTerminationNodeEqual(a,b Node,active map[sourceParsedNodePair]bool)(bool,bool){
 if active==nil||!sourceTerminationProductKnown(a)||!sourceTerminationProductKnown(b){return false,false}
 if reflect.TypeOf(a)!=reflect.TypeOf(b){return false,true}
 if a==b{return true,true}
 l,lk:=sourceTerminationPrimarySlots(a);r,rk:=sourceTerminationPrimarySlots(b)
 if !lk||!rk{return sourceProgramScopeNodeEqual(a,b,active)}
 pair:=sourceParsedNodePair{a,b};if active[pair]{return false,false};active[pair]=true;defer delete(active,pair)
 if x,k:=a.(*Seqn);k{y:=b.(*Seqn);if x.sourceTerminationSeqn!=nil||y.sourceTerminationSeqn!=nil{return sourceTerminationSeqnEqual(x,y,func(a,b Node)(bool,bool){return sourceTerminationNodeEqual(a,b,active)})}}
 if len(l)!=len(r){return false,false}
 for i,v:=range l{same,k:=sourceTerminationSilverSlotEqual(v,r[i],active);if !k||!same{return same,k}}
 return true,true
}
func sourceTerminationSilverSlotEqual(a,b any,active map[sourceParsedNodePair]bool)(bool,bool){
 eq:=func(x,y Node)(bool,bool){return sourceTerminationNodeEqual(x,y,active)}
 if l,k:=sourcePIMemberVectorView(a);k{
   r,k:=sourcePIMemberVectorView(b);if !k{return false,false}
   return scopedSourceMethodCallVectorEqual(l,r,func(a,b any)(bool,bool){x,xk:=a.(Node);y,yk:=b.(Node);if !xk||!yk{return false,false};return eq(x,y)})
 }
 if _,k:=sourcePIMemberVectorView(b);k{return false,false}
 switch x:=a.(type){
 case ScopedSourceDomainTypeMap0:y,k:=b.(ScopedSourceDomainTypeMap0);return k&&x.source==y.source,k&&x.known()&&y.known()
 case *sourceTerminationTypeListMap:y,k:=b.(*sourceTerminationTypeListMap);if !k{return false,false};return sourceTerminationListMapEqual(x,y)
 case sourceoption.Option[*sourceInterpretationMap]:
   y,k:=b.(sourceoption.Option[*sourceInterpretationMap]);if !k||!x.Known()||!y.Known()||x.IsDefined()||y.IsDefined(){return false,false};return true,true
 case sourceoption.Option[string]:
   y,k:=b.(sourceoption.Option[string]);if !k||!x.Known()||!y.Known(){return false,false}
   if sourceoption.Same(x,y){return true,true};if x.IsEmpty()||y.IsEmpty(){return false,true}
   return SourceCauseStringEqual(x.Get(),y.Get())
 case bool:y,k:=b.(bool);return k&&x==y,true
 }
 if l,k:=sourceTerminationListNodeView(a);k{
   if r,k:=sourceTerminationListNodeView(b);k{return sourcewriterlist.Equal(l,r,func(a,b any)(bool,bool){x,xk:=a.(Node);y,yk:=b.(Node);if !xk||!yk{return false,false};return eq(x,y)})}
   if _,k:=sourceTerminationVectorNodeView(b);k{return false,false} // mixed family physical equality held
   return false,true
 }
 if l,k:=sourceTerminationVectorNodeView(a);k{
   if r,k:=sourceTerminationVectorNodeView(b);k{return scopedSourceMethodCallVectorEqual(l,r,eq)}
   if _,k:=sourceTerminationListNodeView(b);k{return false,false}
   return false,true
 }
 if l,k:=sourceTerminationOptionNodeView(a);k{
   r,k:=sourceTerminationOptionNodeView(b);if !k{return false,true}
   if !l.Known()||!r.Known(){return false,false}
   if sourceoption.Same(l,r){return true,true}
   if l.IsEmpty()||r.IsEmpty(){return false,true}
   return eq(l.Get(),r.Get())
 }
 switch x:=a.(type){
 case string:y,k:=b.(string);if !k{return false,true};return SourceCauseStringEqual(x,y)
 case Node:y,k:=b.(Node);if !k{return false,true};return eq(x,y)
 default:return false,false
 }
}
func sourceTerminationSilverSlotIdentity(a,b any)(bool,bool){
 if x,k:=sourceTerminationListNodeView(a);k{
   y,k:=sourceTerminationListNodeView(b);if !k{return false,true};return sourcewriterlist.Same(x,y)
 }
 if x,k:=sourceTerminationVectorNodeView(a);k{
   y,k:=sourceTerminationVectorNodeView(b);if !k{return false,true};return sourcewritervec.Same(x,y)
 }
 if x,k:=sourceTerminationOptionNodeView(a);k{
   y,k:=sourceTerminationOptionNodeView(b);if !k{return false,true}
   if !x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 }
 switch x:=a.(type){
 case Node:y,k:=b.(Node);if !k{return false,true};return x==y,sourceTerminationProductKnown(x)&&sourceTerminationProductKnown(y)
 case string:_,k:=b.(string);return false,k // String reference identity is not inferred
 }
 return false,false
}
