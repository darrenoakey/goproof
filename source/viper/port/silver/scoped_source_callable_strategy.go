// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Program.scala365–393/465–493 primary products; Strategy.scala
// unmatched child map and Rewritable.scala repeated lazy equality.
package silver
import(
 "reflect"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
func sourceCallableRewriteValue[A Node](v A,rewrite func(Node)(Node,bool))(A,bool){
 var no A
 n,known:=rewrite(v);if !known{return no,false}
 out,ok:=n.(A);return out,ok&&sourcePureFunctionNodeOwned(out)
}
func sourceCallableMapOption(v sourceoption.Option[Exp],rewrite func(Node)(Node,bool))(sourceoption.Option[Exp],bool){
 if !v.Known(){return sourceoption.Option[Exp]{},false}
 if v.IsEmpty(){return sourceoption.None[Exp](),true}
 next,known:=sourceCallableRewriteValue(v.Get(),rewrite);if !known{return sourceoption.Option[Exp]{},false}
 return sourceoption.Some(next),true
}
func sourceCallableOptionSlot(slot any,o sourceoption.Option[Exp])bool{
 body,ok:=slot.(rt.Option[Exp]);return ok&&o.Known()&&body.IsEmpty()==o.IsEmpty()&&(body.IsEmpty()||body.Get()==o.Get())
}
func sourceCallableVecSlot[A Node](slot any,native []A,v sourcewritervec.SourceWriterEffectVector[A])bool{
 got,ok:=slot.([]A);if !ok||!v.Known()||len(native)!=v.Len()||len(got)!=len(native)||reflect.ValueOf(got).Pointer()!=reflect.ValueOf(native).Pointer(){return false}
 for i,x:=range native{if Node(x)!=Node(v.At(i)){return false}}
 return true
}
func sourceCallableNameSlot(slot any,name string)bool{n,ok:=slot.(string);return ok&&n==name}
func sourcePureFunctionReadChildren(x *Function)( ScopedSourcePureFunctionFields,bool){
 var no ScopedSourcePureFunctionFields
 f,known:=ScopedSourcePureFunctionFieldsOf(x);if !known{return no,false}
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name)||!sourceCallableVecSlot(c[1],x.formalArgs,f.Args){return no,false}
 t,ok:=c[2].(Type);if !ok||t!=x.typ{return no,false}
 if !sourceCallableVecSlot(c[3],x.pres,f.Pres){return no,false}
 if !sourceCallableVecSlot(c[4],x.posts,f.Posts){return no,false}
 if !sourceCallableOptionSlot(c[5],f.Body){return no,false}
 return f,true
}
func sourcePureFunctionChildrenEqual(x *Function,f,mapped ScopedSourcePureFunctionFields,mappedType Type,equal func(Node,Node)(bool,bool))(bool,bool){
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name){return false,false}
 same,known:=SourceCauseStringEqual(x.name,x.name);if !known||!same{return same,known}
 if !sourceCallableVecSlot(c[1],x.formalArgs,f.Args){return false,false}
 same,known=scopedSourceMethodCallVectorEqual(f.Args,mapped.Args,func(a,b *LocalVarDecl)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 t,ok:=c[2].(Type);if !ok||t!=x.typ{return false,false}
 same,known=equal(t,mappedType);if !known||!same{return same,known}
 if !sourceCallableVecSlot(c[3],x.pres,f.Pres){return false,false}
 same,known=scopedSourceMethodCallVectorEqual(f.Pres,mapped.Pres,func(a,b Exp)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceCallableVecSlot(c[4],x.posts,f.Posts){return false,false}
 same,known=scopedSourceMethodCallVectorEqual(f.Posts,mapped.Posts,func(a,b Exp)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceCallableOptionSlot(c[5],f.Body){return false,false}
 return sourceAccessOptionEqual(f.Body,mapped.Body,func(a,b Exp)(bool,bool){return equal(a,b)})
}
func ScopedSourceRewritePureFunctionChildren(x *Function,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Function,bool){
 f,known:=sourcePureFunctionReadChildren(x);if !known||rewrite==nil||equal==nil{return nil,false}
 args,known:=sourcewritervec.Map(f.Args,func(v *LocalVarDecl)(*LocalVarDecl,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 typ,known:=sourceCallableRewriteValue(x.typ,rewrite);if !known{return nil,false}
 pres,known:=sourcewritervec.Map(f.Pres,func(v Exp)(Exp,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 posts,known:=sourcewritervec.Map(f.Posts,func(v Exp)(Exp,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 body,known:=sourceCallableMapOption(f.Body,rewrite);if !known{return nil,false}
 mapped:=ScopedSourcePureFunctionFields{Args:args,Pres:pres,Posts:posts,Body:body}
 same,known:=sourcePureFunctionChildrenEqual(x,f,mapped,typ,equal);if !known{return nil,false};if same{return x,true}
 _=RewritableObj.primaryConstructors(x)
 meta:=x.GetMetadata();if len(meta)!=3{return nil,false}
 pos,ok:=meta[0].(Position);if !ok{return nil,false}
 info,ok:=meta[1].(Info);if !ok{return nil,false}
 trafo,ok:=meta[2].(ErrorTrafo);if !ok{return nil,false}
 return ScopedSourceNewPureFunction(x.name,typ,mapped,pos,info,trafo)
}
func sourceLibraryFunctionReadChildren(x *Function)( ScopedSourceLibraryFunctionFields,bool){
 var no ScopedSourceLibraryFunctionFields
 f,known:=ScopedSourceLibraryFunctionFieldsOf(x);if !known{return no,false}
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name)||!sourceProgramMetadataSlot(c[1],x.formalArgs,f.Args){return no,false}
 t,ok:=c[2].(Type);if !ok||t!=x.typ{return no,false}
 if !sourceProgramMetadataSlot(c[3],x.pres,f.Pres){return no,false}
 if !sourceProgramMetadataSlot(c[4],x.posts,f.Posts){return no,false}
 if !sourceCallableOptionSlot(c[5],f.Body){return no,false}
 return f,true
}
func sourceLibraryFunctionChildrenEqual(x *Function,f,mapped ScopedSourceLibraryFunctionFields,mappedType Type,equal func(Node,Node)(bool,bool))(bool,bool){
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name){return false,false}
 same,known:=SourceCauseStringEqual(x.name,x.name);if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[1],x.formalArgs,f.Args){return false,false}
 same,known=sourcewriterlist.Equal(f.Args,mapped.Args,func(a,b *LocalVarDecl)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 t,ok:=c[2].(Type);if !ok||t!=x.typ{return false,false}
 same,known=equal(t,mappedType);if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[3],x.pres,f.Pres){return false,false}
 same,known=sourcewriterlist.Equal(f.Pres,mapped.Pres,func(a,b Exp)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[4],x.posts,f.Posts){return false,false}
 same,known=sourcewriterlist.Equal(f.Posts,mapped.Posts,func(a,b Exp)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceCallableOptionSlot(c[5],f.Body){return false,false}
 return sourceAccessOptionEqual(f.Body,mapped.Body,func(a,b Exp)(bool,bool){return equal(a,b)})
}
func ScopedSourceRewriteLibraryFunctionChildren(x *Function,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Function,bool){
 f,known:=sourceLibraryFunctionReadChildren(x);if !known||rewrite==nil||equal==nil{return nil,false}
 args,known:=sourcewriterlist.MapQualified(f.Args,func(v *LocalVarDecl)(*LocalVarDecl,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 typ,known:=sourceCallableRewriteValue(x.typ,rewrite);if !known{return nil,false}
 pres,known:=sourcewriterlist.MapQualified(f.Pres,func(v Exp)(Exp,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 posts,known:=sourcewriterlist.MapQualified(f.Posts,func(v Exp)(Exp,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 body,known:=sourceCallableMapOption(f.Body,rewrite);if !known{return nil,false}
 mapped:=ScopedSourceLibraryFunctionFields{Args:args,Pres:pres,Posts:posts,Body:body}
 same,known:=sourceLibraryFunctionChildrenEqual(x,f,mapped,typ,equal);if !known{return nil,false};if same{return x,true}
 _=RewritableObj.primaryConstructors(x)
 meta:=x.GetMetadata();if len(meta)!=3{return nil,false}
 pos,ok:=meta[0].(Position);if !ok{return nil,false}
 info,ok:=meta[1].(Info);if !ok{return nil,false}
 trafo,ok:=meta[2].(ErrorTrafo);if !ok{return nil,false}
 return NewScopedSourceLibraryFunction(x.name,typ,mapped,pos,info,trafo)
}
func sourcePredicateReadChildren(x *Predicate)( ScopedSourcePredicateFields,bool){
 var no ScopedSourcePredicateFields
 f,known:=ScopedSourcePredicateFieldsOf(x);if !known{return no,false}
 c:=x.Children();if len(c)!=3||!sourceCallableNameSlot(c[0],x.name)||!sourceCallableVecSlot(c[1],x.formalArgs,f.Args){return no,false}
 if !sourceCallableOptionSlot(c[2],f.Body){return no,false}
 return f,true
}
func sourcePredicateChildrenEqual(x *Predicate,f,mapped ScopedSourcePredicateFields,mappedType Type,equal func(Node,Node)(bool,bool))(bool,bool){
 c:=x.Children();if len(c)!=3||!sourceCallableNameSlot(c[0],x.name){return false,false}
 same,known:=SourceCauseStringEqual(x.name,x.name);if !known||!same{return same,known}
 if !sourceCallableVecSlot(c[1],x.formalArgs,f.Args){return false,false}
 same,known=scopedSourceMethodCallVectorEqual(f.Args,mapped.Args,func(a,b *LocalVarDecl)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceCallableOptionSlot(c[2],f.Body){return false,false}
 return sourceAccessOptionEqual(f.Body,mapped.Body,func(a,b Exp)(bool,bool){return equal(a,b)})
}
func ScopedSourceRewritePredicateChildren(x *Predicate,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Predicate,bool){
 f,known:=sourcePredicateReadChildren(x);if !known||rewrite==nil||equal==nil{return nil,false}
 args,known:=sourcewritervec.Map(f.Args,func(v *LocalVarDecl)(*LocalVarDecl,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 body,known:=sourceCallableMapOption(f.Body,rewrite);if !known{return nil,false}
 mapped:=ScopedSourcePredicateFields{Args:args,Body:body}
 same,known:=sourcePredicateChildrenEqual(x,f,mapped,nil,equal);if !known{return nil,false};if same{return x,true}
 _=RewritableObj.primaryConstructors(x)
 meta:=x.GetMetadata();if len(meta)!=3{return nil,false}
 pos,ok:=meta[0].(Position);if !ok{return nil,false}
 info,ok:=meta[1].(Info);if !ok{return nil,false}
 trafo,ok:=meta[2].(ErrorTrafo);if !ok{return nil,false}
 return ScopedSourceNewPredicate(x.name,mapped,pos,info,trafo)
}
