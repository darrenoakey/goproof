// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable.withChildren changed parsed PFunction/PMethod
// actual primary arguments and independent position second list.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTerminationBindChangedAnnotations(x PAnnotated,values sourcewriterlist.List[*PAnnotation])bool{
 if !sourcePNodeOwned(x)||!values.Known()||!sourceProgramListMatches(values,x.Annotations())||x.pnodeBase().sourceMemberAnnotations!=nil{return false}
 // Actual constructor first-list retains annotations. No new parser
 // PAnnotationsPosition (not part of original primary constructor).
 x.pnodeBase().sourceMemberAnnotations=&sourceParsedMemberAnnotationOwner{x,values}
 _,known:=sourceParsedMemberAnnotations(x);return known
}
func sourceTerminationChangedCallableConstructor(n PMember,mapped sourcewriterlist.List[any])(PMember,bool){
 switch x:=n.(type){
 case *PFunction:
  if _,known:=sourcePFunctionFields(x);!known{return nil,false}
  a,known:=sourceTerminationChangedPosArgs(x,mapped);if !known||len(a)!=10{return nil,false}
  annotations,ok0:=a[0].(sourcewriterlist.List[*PAnnotation])
  kw,ok1:=a[1].(*PReserved);id,ok2:=a[2].(*PIdnDef);args,ok3:=a[3].(*sourceParsedArgGroup);colon,ok4:=a[4].(*PReserved);typ,ok5:=a[5].(PType)
  pres,ok6:=a[6].(*PSpecs);posts,ok7:=a[7].(*PSpecs);body,ok8:=a[8].(sourceoption.Option[*PBracedExp]);pos,ok9:=a[9].(Pos)
  if !ok0||!ok1||!ok2||!ok3||!ok4||!ok5||!ok6||!ok7||!ok8||!ok9||!annotations.Known()||!body.Known()||!sourcePNodeOwned(args){return nil,false}
  newNode:=NewPFunction(annotations.Values(),kw,id,args,colon,typ,pres,posts,sourcePDelimitedProjection(body),pos)
  if !sourceTerminationBindChangedAnnotations(newNode,annotations){return nil,false}
  newNode.sourceFunction=&sourcePFunctionOwner{newNode,sourceParsedArgOwner{args,args.Inner()},pres,posts,body}
  _,known=sourcePFunctionFields(newNode);return newNode,known
 case *PMethod:
  if _,known:=sourcePMethodFields(x);!known{return nil,false}
  a,known:=sourceTerminationChangedPosArgs(x,mapped);if !known||len(a)!=9{return nil,false}
  annotations,ok0:=a[0].(sourcewriterlist.List[*PAnnotation])
  kw,ok1:=a[1].(*PReserved);id,ok2:=a[2].(*PIdnDef);args,ok3:=a[3].(*sourceParsedArgGroup);returns,ok4:=a[4].(sourceoption.Option[*PMethodReturns])
  pres,ok5:=a[5].(*PSpecs);posts,ok6:=a[6].(*PSpecs);body,ok7:=a[7].(sourceoption.Option[*PSeqn]);pos,ok8:=a[8].(Pos)
  if !ok0||!ok1||!ok2||!ok3||!ok4||!ok5||!ok6||!ok7||!ok8||!annotations.Known()||!returns.Known()||!body.Known()||!sourcePNodeOwned(args){return nil,false}
  newNode:=NewPMethod(annotations.Values(),kw,id,args,sourcePDelimitedProjection(returns),pres,posts,sourcePDelimitedProjection(body),pos)
  if !sourceTerminationBindChangedAnnotations(newNode,annotations){return nil,false}
  o:=&sourcePMethodOwner{self:newNode,args:sourceParsedArgOwner{args,args.Inner()},returns:returns,pres:pres,posts:posts,body:body}
  if returns.IsDefined(){o.returnInner=returns.Get().FormalReturns().Inner()}
  newNode.sourceMethod=o
  _,known=sourcePMethodFields(newNode);return newNode,known
 }
 return nil,false
}
func sourceTerminationCallableProductEqual(a,b PMember)(bool,bool){
 if !sourcePNodeOwned(a)||!sourcePNodeOwned(b){return false,false}
 if a==b{return true,true}
 switch x:=a.(type){
 case *PFunction:
  if _,ok:=b.(*PFunction);!ok{return false,false}
  if _,known:=sourcePFunctionFields(x);!known{return false,false}
 case *PMethod:
  if _,ok:=b.(*PMethod);!ok{return false,false}
  if _,known:=sourcePMethodFields(x);!known{return false,false}
 default:return false,false
 }
 left,known:=sourceSkippedPMemberSlots(a);if !known{return false,false}
 right,known:=sourceSkippedPMemberSlots(b);if !known||len(left)!=len(right){return false,false}
 // Source primary product order, no metadata or children lazy demand.
 for i,v:=range left{same,known:=sourceTerminationCallableSlotEqual(v,right[i]);if !known||!same{return same,known}}
 return true,true
}
