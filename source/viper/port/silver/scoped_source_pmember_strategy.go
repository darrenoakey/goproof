// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Rewritable.scala40–45 and Strategy.scala440–444 selected
// nonextension PMember recurseFunc Nil, exact primary product owners.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceSkippedPMemberSlots(n PMember)([]any,bool){
 if !sourcePNodeOwned(n){return nil,false}
 var slots []any
 switch x:=n.(type){
 case *PDomain:
  a,known:=sourceParsedMemberAnnotations(x);if !known{return nil,false}
  o,known:=sourcePDomainFields(x);if !known{return nil,false}
  slots=[]any{a,x.domain,x.idndef,o.typVars,o.interpretations,o.members}
 case *PImport:
  a,known:=sourceParsedMemberAnnotations(x);if !known{return nil,false}
  slots=[]any{a,x.imprt,x.file}
 case *PFields:
  a,known:=sourceParsedMemberAnnotations(x);if !known{return nil,false}
  o:=x.sourceFields;if o==nil||o.self!=x||!sourcePDelimitedRef(x.fields,o.fields)||!sourcePDelimitedOptionMatches(x.s,o.semi){return nil,false}
  slots=[]any{a,x.field,o.fields,o.semi}
 case *PFunction:
  a,known:=sourceParsedMemberAnnotations(x);if !known{return nil,false}
  o,known:=sourcePFunctionFields(x);if !known{return nil,false}
  slots=[]any{a,x.keyword,x.idndef,o.args.group,x.c,x.resultType,o.pres,o.posts,o.body}
 case *PMethod:
  a,known:=sourceParsedMemberAnnotations(x);if !known{return nil,false}
  o,known:=sourcePMethodFields(x);if !known{return nil,false}
  slots=[]any{a,x.keyword,x.idndef,o.args.group,o.returns,o.pres,o.posts,o.body}
 case *PPredicate:
  a,known:=sourceParsedMemberAnnotations(x);if !known{return nil,false}
  o,known:=sourcePPredicateFields(x);if !known{return nil,false}
  slots=[]any{a,x.keyword,x.idndef,o.args.group,o.body}
 default:return nil,false
 }
 return slots,true
}
func sourceSkippedPMemberSlotMatches(source,native any)bool{
 switch x:=source.(type){
 case sourcewriterlist.List[*PAnnotation]:
  y,ok:=native.([]*PAnnotation);return ok&&sourceProgramListMatches(x,y)
 case sourceoption.Option[*sourcePDomainTypeVars]:
  y,ok:=native.(rt.Option[*sourcePDomainTypeVars]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourceoption.Option[*PDomainInterpretations]:
  y,ok:=native.(rt.Option[*PDomainInterpretations]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourceoption.Option[*PReserved]:
  y,ok:=native.(rt.Option[*PReserved]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourceoption.Option[*PMethodReturns]:
  y,ok:=native.(rt.Option[*PMethodReturns]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourceoption.Option[*PSeqn]:
  y,ok:=native.(rt.Option[*PSeqn]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case sourceoption.Option[*PBracedExp]:
  y,ok:=native.(rt.Option[*PBracedExp]);return ok&&sourcePDelimitedOptionMatches(y,x)
 case PNode:
  y,ok:=native.(PNode);return ok&&sourcePDelimitedRef(x,y)
 };return false
}
func sourceSkippedPMemberSlotSame(a,b any)(bool,bool){
 switch x:=a.(type){
 case sourcewriterlist.List[*PAnnotation]:y,ok:=b.(sourcewriterlist.List[*PAnnotation]);if !ok{return false,false};return sourcewriterlist.Same(x,y)
 case sourceoption.Option[*sourcePDomainTypeVars]:y,ok:=b.(sourceoption.Option[*sourcePDomainTypeVars]);if !ok{return false,false};if !x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 case sourceoption.Option[*PDomainInterpretations]:y,ok:=b.(sourceoption.Option[*PDomainInterpretations]);if !ok{return false,false};if !x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 case sourceoption.Option[*PReserved]:y,ok:=b.(sourceoption.Option[*PReserved]);if !ok{return false,false};if !x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 case sourceoption.Option[*PMethodReturns]:y,ok:=b.(sourceoption.Option[*PMethodReturns]);if !ok||!x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 case sourceoption.Option[*PSeqn]:y,ok:=b.(sourceoption.Option[*PSeqn]);if !ok||!x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 case sourceoption.Option[*PBracedExp]:y,ok:=b.(sourceoption.Option[*PBracedExp]);if !ok{return false,false};if !x.Known()||!y.Known(){return false,false};return sourceoption.Same(x,y),true
 case PNode:y,ok:=b.(PNode);if !ok||!sourcePNodeOwned(x)||!sourcePNodeOwned(y){return false,false};return x==y,true
 };return false,false
}
func sourceSkippedPMemberChildren(n PMember)(sourcewriterlist.List[any],bool){
 var no sourcewriterlist.List[any]
 slots,known:=sourceSkippedPMemberSlots(n);if !known{return no,false}
 b:=n.pnodeBase()
 _,known=b.children.GetQualified(func()([]any,bool){
  i:=0
  list,known:=sourcewriterlist.FromIteratorQualified(func()(any,bool,bool){
   if i==len(slots){return nil,false,true}
   v:=slots[i];i++;return v,true,true
  });if !known{return nil,false}
  b.sourceSkippedMemberChildren=list
  return n.ProductElements(),true
 },func(raw []any)bool{
  list:=b.sourceSkippedMemberChildren
  if !list.Known()||list.Len()!=len(slots)||len(raw)!=len(slots){return false}
  i:=0;ok:=true
  list.Each(func(v any){same,known:=sourceSkippedPMemberSlotSame(v,slots[i]);if !known||!same||!sourceSkippedPMemberSlotMatches(v,raw[i]){ok=false};i++})
  return ok
 })
 if !known{return no,false};return b.sourceSkippedMemberChildren,true
}
func sourceRewriteSkippedPMember(n PMember,empty sourceoption.Option[sourcewriterlist.List[any]])(PMember,bool){
 // Original recurseFunc.lift(n) Some(Nil), then fold to actual
 // canonical immutable empty Set. All contains demands are false,
 // no element hash/equality callback.
 if !empty.Known()||empty.IsEmpty()||!empty.Get().Known()||!empty.Get().IsEmpty(){return nil,false}
 ops,known:=scalachamp.NewOps(func(any)(uint32,bool){return 0,false},func(any,any)(bool,bool){return false,false},func(any,any)(bool,bool){return false,false})
 if !known{return nil,false}
 allowed,known:=scalachamp.Empty(ops,scalachamp.SetFactory);if !known{return nil,false}
 children,known:=sourceSkippedPMemberChildren(n);if !known{return nil,false}
 mapped,known:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){yes,known:=allowed.Contains(v);if !known||yes{return nil,false};return v,true});if !known{return nil,false}
 original,known:=sourceSkippedPMemberChildren(n);if !known{return nil,false}
 same,known:=sourcewriterlist.Equal(original,mapped,sourceSkippedPMemberSlotSame)
 if !known||!same{return nil,false}
 return n,true
}
