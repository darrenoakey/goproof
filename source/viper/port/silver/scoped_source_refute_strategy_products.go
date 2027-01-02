// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original selected Silver case-class products and changed Rewritable
// direct constructors for Refute Strategy List method/body lane.
package silver
import("reflect";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceRefuteNodeEqual(a,b Node,active map[sourceParsedNodePair]bool)(bool,bool){
 left,lk:=sourceRefuteStrategySlots(a);right,rk:=sourceRefuteStrategySlots(b)
 if !lk||!rk||active==nil{return false,false}
 if reflect.TypeOf(a)!=reflect.TypeOf(b){return false,true}
 if a==b{return true,true}
 pair:=sourceParsedNodePair{a,b};if active[pair]{return false,false};active[pair]=true;defer delete(active,pair)
 if len(left)!=len(right){return false,false}
 for i,v:=range left{
  same,known:=sourceRefuteStrategySlotEqual(v,right[i],active);if !known||!same{return same,known}
 }
 return true,true
}
func sourceRefuteStrategySlotEqual(a,b any,active map[sourceParsedNodePair]bool)(bool,bool){
 eq:=func(a,b Node)(bool,bool){return sourceRefuteNodeEqual(a,b,active)}
 switch x:=a.(type){
 case string:y,k:=b.(string);if !k{return false,false};return SourceCauseStringEqual(x,y)
 case Node:y,k:=b.(Node);if !k{return false,false};return eq(x,y)
 case sourceoption.Option[*Seqn]:y,k:=b.(sourceoption.Option[*Seqn]);if !k{return false,false};return sourceMethodBodyEqual(x,y,eq)
 case sourcewriterlist.List[*LocalVarDecl]:
  y,k:=b.(sourcewriterlist.List[*LocalVarDecl]);if !k{return false,false};return sourceParsedListEqual(x,y,eq)
 case sourcewriterlist.List[Declaration]:
  y,k:=b.(sourcewriterlist.List[Declaration]);if !k{return false,false}
  return sourcewriterlist.Equal(x,y,func(a,b Declaration)(bool,bool){n,nk:=a.(Node);m,mk:=b.(Node);if !nk||!mk{return false,false};return eq(n,m)})
 case sourcewritervec.SourceWriterEffectVector[Exp]:
  y,k:=b.(sourcewritervec.SourceWriterEffectVector[Exp]);if !k{return false,false}
  return scopedSourceMethodCallVectorEqual(x,y,func(a,b Exp)(bool,bool){return eq(a,b)})
 case sourcewriterlist.List[Exp]:
  y,k:=b.(sourcewriterlist.List[Exp]);if !k{return false,false};return sourceParsedListEqual(x,y,eq)
 case sourcewriterlist.List[Stmt]:
  y,k:=b.(sourcewriterlist.List[Stmt]);if !k{return false,false};return sourceParsedListEqual(x,y,eq)
 }
 return false,false
}
func sourceRefuteChangedNodeArgs(n Node,mapped sourcewriterlist.List[any])([]any,bool){
 if !sourcePureFunctionNodeOwned(n)||!mapped.Known(){return nil,false}
 _=RewritableObj.primaryConstructors(n)
 // Original secondArgList Seq.empty then Node.getMetadata actual
 // default position/info/errT Seq; firstArgList ++ secondArgList.
 second:=sourcewriterlist.Nil[any]()
 raw:=n.GetMetadata();if len(raw)!=3{return nil,false}
 pos,pok:=raw[0].(Position);info,iok:=raw[1].(Info);trafo,tok:=raw[2].(ErrorTrafo)
 if !pok||!iok||!tok{return nil,false}
 second=sourcewriterlist.Literal[any](pos,info,trafo)
 return sourcewriterlist.Concat(mapped,second).Values(),true
}
func sourceRefuteChangedConstructor(n Node,mapped sourcewriterlist.List[any])(Node,bool){
 a,known:=sourceRefuteChangedNodeArgs(n,mapped);if !known||len(a)<3{return nil,false}
 count:=len(a)-3
 pos,pok:=a[count].(Position);info,iok:=a[count+1].(Info);errT,eok:=a[count+2].(ErrorTrafo)
 if !pok||!iok||!eok{return nil,false}
 switch n.(type){
 case *Method:
  if count!=6{return nil,false}
  name,k0:=a[0].(string);args,k1:=a[1].(sourcewriterlist.List[*LocalVarDecl]);returns,k2:=a[2].(sourcewriterlist.List[*LocalVarDecl]);pres,k3:=a[3].(sourcewriterlist.List[Exp]);posts,k4:=a[4].(sourcewriterlist.List[Exp]);body,k5:=a[5].(sourceoption.Option[*Seqn])
  if !k0||!k1||!k2||!k3||!k4||!k5{return nil,false}
  return newSourceParsedMethod(name,ScopedSourceLibraryMethodFields{Args:args,Returns:returns,Pres:pres,Posts:posts,Body:body},false,pos,info,errT)
 case *Seqn:
  if count!=2{return nil,false}
  if x,k:=n.(*Seqn);k&&x.sourceTerminationSeqn!=nil{
     if _,k:=sourceTerminationSeqnFields(x);!k{return nil,false}
     ss,k:=sourcePIMemberSeq[Stmt](a[0]);if !k{return nil,false}
     decls,k:=sourcePIMemberSeq[Declaration](a[1]);if !k{return nil,false}
     return sourceNewTerminationSeqn(sourceTerminationSeqnFieldsValue{ss,decls},pos,info,errT)
  }
  ss,k0:=a[0].(sourcewriterlist.List[Stmt]);decls,k1:=a[1].(sourcewriterlist.List[Declaration]);if !k0||!k1{return nil,false}
  return newSourceParsedSeqn(sourceParsedSeqnFields{statements:ss,declarations:decls},pos,info,errT)
 case *While:
  if count!=3{return nil,false}
  cond,k0:=a[0].(Exp);invs,k1:=a[1].(sourcewriterlist.List[Exp]);body,k2:=a[2].(*Seqn);if !k0||!k1||!k2{return nil,false}
  return newSourceParsedWhile(cond,invs,body,pos,info,errT)
 case *If:
  if count!=3{return nil,false}
  cond,k0:=a[0].(Exp);thn,k1:=a[1].(*Seqn);els,k2:=a[2].(*Seqn);if !k0||!k1||!k2{return nil,false}
  return NewIf(cond,thn,els,pos,info,errT),true
 }
 // Other changed products deliberately held; selected rule changes
 // statement nesting rather than expression leaf or type.
 return nil,false
}
