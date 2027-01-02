// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Expression.scala394–405 actual library FuncApp List args first-list
// product, separate type metadata and concrete source Check List.
package silver
import(
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type scopedSourceFuncAppListOwner struct{
 self *FuncApp
 name string
 typ Type
 args sourcewriterlist.List[Exp]
 check sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceFuncAppListMarked(x *FuncApp)bool{return x!=nil&&x.sourceListArgs!=nil}
func scopedSourceFuncAppListInputs(args sourcewriterlist.List[Exp],typ Type)bool{
 return args.Known()&&sourcePureFunctionNodeOwned(typ)&&sourcewriterlist.Forall(args,sourcePureFunctionNodeOwnedExp)
}
func ScopedSourceNewFuncAppList(name string,args sourcewriterlist.List[Exp],pos Position,info Info,typ Type,errT ErrorTrafo)(*FuncApp,bool){
 if !scopedSourceFuncAppListInputs(args,typ){return nil,false}
 x:=NewFuncApp(name,args.Values(),pos,info,typ,errT)
 x.sourceListArgs=&scopedSourceFuncAppListOwner{self:x,name:name,typ:typ,args:args}
 _,known:=ScopedSourceFuncAppListArgs(x);return x,known
}
func ScopedSourceFuncAppListApply(f *Function,args sourcewriterlist.List[Exp],pos Position,info Info,errT ErrorTrafo)(*FuncApp,bool){
 if _,known:=ScopedSourceLibraryFunctionFieldsOf(f);!known||!args.Known(){return nil,false}
 // Actual companion first name,args then metadata and independent typ getter.
 return ScopedSourceNewFuncAppList(f.Name(),args,pos,info,f.Typ(),errT)
}
func ScopedSourceFuncAppListArgs(x *FuncApp)(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp]
 if !ScopedSourceFuncAppListMarked(x)||x.Self()!=x||ScopedSourceFuncAppVectorMarked(x){return no,false}
 o:=x.sourceListArgs
 if o.self!=x||o.name!=x.funcname||o.typ!=x.typ||!scopedSourceFuncAppListInputs(o.args,o.typ)||!sourceProgramListMatches(o.args,x.args){return no,false}
 return o.args,true
}
func sourceFuncAppListHash(x *FuncApp,hash func(Exp)(uint32,bool))(uint32,bool){
 args,known:=ScopedSourceFuncAppListArgs(x);if !known||hash==nil{return 0,false}
 name,known:=scalavalue.ScalaUTF16StringHash(x.funcname);if !known{return 0,false}
 h,known:=sourcewriterlist.Hash(args,hash);if !known{return 0,false}
 return scalavalue.ScalaCaseClassValueHash("FuncApp",name,h)
}
func sourceFuncAppListEqual(a,b *FuncApp,equal func(Exp,Exp)(bool,bool))(bool,bool){
 x,xk:=ScopedSourceFuncAppListArgs(a);y,yk:=ScopedSourceFuncAppListArgs(b)
 if !xk||!yk||equal==nil{return false,false}
 if a==b{return true,true}
 same,known:=SourceCauseStringEqual(a.funcname,b.funcname);if !known||!same{return same,known}
 return sourcewriterlist.Equal(x,y,equal)
}
func sourceFuncAppListNodes(x *FuncApp)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node]
 args,known:=ScopedSourceFuncAppListArgs(x);if !known{return no,false}
 nodes,known:=sourcewriterlist.CovariantView[Exp,Node](args);if !known{return no,false}
 return sourcewriterlist.Concat(nodes,sourcewriterlist.Literal[Node](x.typ)),true
}
func sourceFuncAppListCheck(x *FuncApp)[]*ConsistencyError{
 args,known:=ScopedSourceFuncAppListArgs(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List FuncApp check"})}
 o:=x.sourceListArgs
 result,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    result,k:=sourceApplicationPureList(args);if !k{return nil,false};o.check=result
    return o.check.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List FuncApp check cache"})};return result
}
func sourceFuncAppListWithMeta(x *FuncApp,second []any)(*FuncApp,bool){
 args,known:=ScopedSourceFuncAppListArgs(x);if !known||len(second)!=4{return nil,false}
 c:=x.Children();if len(c)!=2{return nil,false}
 name,ok:=c[0].(string);if !ok||name!=x.funcname||!sourceProgramMetadataSlot(c[1],x.args,args){return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 typ,ok:=second[2].(Type);if !ok||typ!=x.typ{return nil,false}
 trafo,ok:=second[3].(ErrorTrafo);if !ok{return nil,false}
 return ScopedSourceNewFuncAppList(name,args,pos,info,typ,trafo)
}

// Original Strategy.scala unmatched primary product mapping: scalar name,
// complete actual List.map, then repeated lazy Children equality.
func ScopedSourceRewriteFuncAppList(x *FuncApp,rewrite func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))(*FuncApp,bool){
 args,known:=ScopedSourceFuncAppListArgs(x);if !known||rewrite==nil||equal==nil{return nil,false}
 c:=x.Children();if len(c)!=2{return nil,false}
 name,ok:=c[0].(string);if !ok||name!=x.funcname||!sourceProgramMetadataSlot(c[1],x.args,args){return nil,false}
 mapped,known:=sourcewriterlist.MapQualified(args,rewrite);if !known{return nil,false}
 c=x.Children();if len(c)!=2{return nil,false}
 old,ok:=c[0].(string);if !ok||old!=name||!sourceProgramMetadataSlot(c[1],x.args,args){return nil,false}
 same,known:=SourceCauseStringEqual(old,name);if !known{return nil,false}
 if same{same,known=sourcewriterlist.Equal(args,mapped,equal);if !known{return nil,false}}
 if same{return x,true}
 _=RewritableObj.primaryConstructors(x)
 pos,info,typ,trafo:=x.Pos(),x.Info(),x.Typ(),x.ErrT()
 return ScopedSourceNewFuncAppList(name,mapped,pos,info,typ,trafo)
}
