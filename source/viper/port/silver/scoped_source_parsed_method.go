// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Method parsed source List signature and selected abstract
// full method; actual null contracts/body and None body remain distinct.
// Concrete Some body and runtime canonical Vector0 capability held.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
type sourceParsedMethodOwner struct{
 self *Method
 name string
 partial bool
 fields ScopedSourceLibraryMethodFields
 scope sourcewriterlist.List[Declaration]
 check,returnCheck sourcewriterlist.List[*ConsistencyError]
}
func sourceParsedMethodMarked(x *Method)bool{return x!=nil&&x.sourceParsedMethod!=nil}
func sourceParsedMethodInputs(f ScopedSourceLibraryMethodFields,partial bool)bool{
 if !f.Args.Known()||!f.Returns.Known()||!sourcewriterlist.Forall(f.Args,func(a *LocalVarDecl)bool{return a!=nil&&a.Self()==a})||!sourcewriterlist.Forall(f.Returns,func(a *LocalVarDecl)bool{return a!=nil&&a.Self()==a}){return false}
 if partial{return !f.Pres.Known()&&!f.Posts.Known()&&!f.Body.Known()}
 if !f.Pres.Known()||!f.Posts.Known()||!f.Body.Known()||!sourcewriterlist.Forall(f.Pres,sourcePureFunctionNodeOwnedExp)||!sourcewriterlist.Forall(f.Posts,sourcePureFunctionNodeOwnedExp){return false}
 if f.Body.IsEmpty(){return true}
 _,known:=sourceParsedSeqnFieldsOf(f.Body.Get());return known
}
func newSourceParsedMethod(name string,f ScopedSourceLibraryMethodFields,partial bool,pos Position,info Info,errT ErrorTrafo)(*Method,bool){
 if !sourceParsedMethodInputs(f,partial){return nil,false}
 var pres,posts []Exp
 body:=rt.None[*Seqn]()
 if !partial{pres,posts=f.Pres.Values(),f.Posts.Values();if f.Body.IsDefined(){body=rt.Some(f.Body.Get())}}
 // Original partial null body and complete None match labels Nil;
 // Some actual source body retains its reference and source Option.
 x:=&Method{name:name,formalArgs:f.Args.Values(),formalReturns:f.Returns.Values(),pres:pres,posts:posts,body:body}
 x.pos,x.info,x.errT=pos,info,errT;x.InitSelf(x)
 args,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](f.Args);if !known{return nil,false}
 returns,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](f.Returns);if !known{return nil,false}
 scope:=sourcewriterlist.Concat(args,returns)
 labels,known:=sourceParsedMethodBodyLabels(f.Body,partial);if !known{return nil,false}
 labelDecls,known:=sourcewriterlist.CovariantView[*Label,Declaration](labels);if !known{return nil,false}
 scope=sourcewriterlist.Concat(scope,labelDecls)
 x.scopedDecls=scope.Values()
 x.sourceParsedMethod=&sourceParsedMethodOwner{self:x,name:name,partial:partial,fields:f,scope:scope}
 _,known=sourceParsedMethodFields(x);return x,known
}
func sourceParsedMethodFields(x *Method)(*sourceParsedMethodOwner,bool){
 if !sourceParsedMethodMarked(x)||x.Self()!=x||ScopedSourceDefaultMethodMarked(x)||ScopedSourceLibraryMethodMarked(x)||x.sourceOutlineVectors!=nil{return nil,false}
 o:=x.sourceParsedMethod;f:=o.fields
 if o.self!=x||o.name!=x.name||!sourceParsedMethodInputs(f,o.partial)||!sourceProgramListMatches(f.Args,x.formalArgs)||!sourceProgramListMatches(f.Returns,x.formalReturns)||!sourceProgramListMatches(o.scope,x.scopedDecls){return nil,false}
 if o.partial{return o,x.pres==nil&&x.posts==nil&&x.body.IsEmpty()}
 return o,sourceProgramListMatches(f.Pres,x.pres)&&sourceProgramListMatches(f.Posts,x.posts)&&x.body.IsEmpty()==f.Body.IsEmpty()&&(f.Body.IsEmpty()||x.body.Get()==f.Body.Get())
}
func sourceParsedMethodOrPanic(x *Method)*sourceParsedMethodOwner{
 o,known:=sourceParsedMethodFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method owner"})};return o
}
func sourceParsedMethodComplete(x *Method)*sourceParsedMethodOwner{
 o:=sourceParsedMethodOrPanic(x);if o.partial{panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Method null contracts/body"})};return o
}
func sourceParsedMethodCheck(x *Method)[]*ConsistencyError{
 o:=sourceParsedMethodComplete(x)
 return sourceListMethodCheck(x,o.fields,&o.check,&o.returnCheck)
}
func sourceParsedMethodNodeList(x *Method)sourcewriterlist.List[Node]{
 o:=sourceParsedMethodComplete(x);f:=o.fields
 a,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](f.Args);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method Nodes args"})}
 r,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](f.Returns);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method Nodes returns"})}
 combined:=sourcewriterlist.Concat(a,r)
 p,known:=sourcewriterlist.CovariantView[Exp,Node](f.Pres);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method Nodes pres"})}
 combined=sourcewriterlist.Concat(combined,p)
 q,known:=sourcewriterlist.CovariantView[Exp,Node](f.Posts);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method Nodes posts"})}
 combined=sourcewriterlist.Concat(combined,q)
 var body sourcewriterlist.List[Node]
 if f.Body.IsEmpty(){body=sourcewriterlist.Nil[Node]()}else{body=sourcewriterlist.Literal[Node](f.Body.Get())}
 return sourcewriterlist.Concat(combined,body)
}
func sourceParsedMethodNodes(x *Method)[]Node{return sourceParsedMethodNodeList(x).Values()}
func sourceParsedMethodWithMeta(x *Method,second []any)(*Method,bool){
 o,known:=sourceParsedMethodFields(x);if !known||o.partial||len(second)!=3{return nil,false};f:=o.fields
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name)||!sourceProgramMetadataSlot(c[1],x.formalArgs,f.Args)||!sourceProgramMetadataSlot(c[2],x.formalReturns,f.Returns)||!sourceProgramMetadataSlot(c[3],x.pres,f.Pres)||!sourceProgramMetadataSlot(c[4],x.posts,f.Posts)||!sourceMethodBodySlot(c[5],f.Body){return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 return newSourceParsedMethod(x.name,f,false,pos,info,trafo)
}

func sourceParsedMethodBodyLabels(body sourceoption.Option[*Seqn],partial bool)(sourcewriterlist.List[*Label],bool){
 var no sourcewriterlist.List[*Label]
 if partial{if body.Known(){return no,false};return sourcewriterlist.Nil[*Label](),true}
 if !body.Known(){return no,false}
 if body.IsEmpty(){return sourcewriterlist.Nil[*Label](),true}
 return sourceMethodLabelsSource(body.Get())
}
func sourceParsedMethodBodyOrAssume(x *Method)*Seqn{
 o:=sourceParsedMethodComplete(x)
 if o.fields.Body.IsEmpty(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method canonical Vector0 capability held"})}
 result,known:=x.bodyOrAssume.GetQualified(func()(*Seqn,bool){return o.fields.Body.Get(),true},func(v *Seqn)bool{return v==o.fields.Body.Get()})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method bodyOrAssumeFalse Some"})};return result
}
