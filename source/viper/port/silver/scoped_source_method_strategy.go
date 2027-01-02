// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Program.scala404–432 Method primary fields, source Strategy
// unmatched child map and Rewritable repeated Children equality.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
func sourceMethodBodySlot(slot any,body sourceoption.Option[*Seqn])bool{
 projected,ok:=slot.(rt.Option[*Seqn]);return ok&&body.Known()&&projected.IsEmpty()==body.IsEmpty()&&(body.IsEmpty()||projected.Get()==body.Get())
}
func sourceMethodBodyMap(v sourceoption.Option[*Seqn],rewrite func(Node)(Node,bool))(sourceoption.Option[*Seqn],bool){
 if !v.Known(){return sourceoption.Option[*Seqn]{},false}
 if v.IsEmpty(){return sourceoption.None[*Seqn](),true}
 next,known:=sourceCallableRewriteValue(v.Get(),rewrite);if !known{return sourceoption.Option[*Seqn]{},false}
 return sourceoption.Some(next),true
}
func sourceMethodBodyEqual(a,b sourceoption.Option[*Seqn],equal func(Node,Node)(bool,bool))(bool,bool){
 if !a.Known()||!b.Known(){return false,false}
 if sourceoption.Same(a,b){return true,true}
 if a.IsEmpty()||b.IsEmpty(){return false,true}
 return equal(a.Get(),b.Get())
}
func sourceDefaultMethodReadChildren(x *Method)(ScopedSourceDefaultMethodFields,bool){
 var no ScopedSourceDefaultMethodFields
 f,known:=ScopedSourceDefaultMethodFieldsOf(x);if !known{return no,false}
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name){return no,false}
 if !sourceCallableVecSlot(c[1],x.formalArgs,f.Args){return no,false}
 if !sourceCallableVecSlot(c[2],x.formalReturns,f.Returns){return no,false}
 if !sourceCallableVecSlot(c[3],x.pres,f.Pres){return no,false}
 if !sourceCallableVecSlot(c[4],x.posts,f.Posts){return no,false}
 if !sourceMethodBodySlot(c[5],f.Body){return no,false}
 return f,true
}
func sourceDefaultMethodChildrenEqual(x *Method,f,mapped ScopedSourceDefaultMethodFields,equal func(Node,Node)(bool,bool))(bool,bool){
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name){return false,false}
 same,known:=SourceCauseStringEqual(x.name,x.name);if !known||!same{return same,known}
 if !sourceCallableVecSlot(c[1],x.formalArgs,f.Args){return false,false}
 same,known=scopedSourceMethodCallVectorEqual(f.Args,mapped.Args,func(a,b *LocalVarDecl)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceCallableVecSlot(c[2],x.formalReturns,f.Returns){return false,false}
 same,known=scopedSourceMethodCallVectorEqual(f.Returns,mapped.Returns,func(a,b *LocalVarDecl)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceCallableVecSlot(c[3],x.pres,f.Pres){return false,false}
 same,known=scopedSourceMethodCallVectorEqual(f.Pres,mapped.Pres,func(a,b Exp)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceCallableVecSlot(c[4],x.posts,f.Posts){return false,false}
 same,known=scopedSourceMethodCallVectorEqual(f.Posts,mapped.Posts,func(a,b Exp)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceMethodBodySlot(c[5],f.Body){return false,false}
 return sourceMethodBodyEqual(f.Body,mapped.Body,equal)
}
func ScopedSourceRewriteDefaultMethodChildren(x *Method,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Method,bool){
 f,known:=sourceDefaultMethodReadChildren(x);if !known||rewrite==nil||equal==nil{return nil,false}
 args,known:=sourcewritervec.Map(f.Args,func(v *LocalVarDecl)(*LocalVarDecl,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 returns,known:=sourcewritervec.Map(f.Returns,func(v *LocalVarDecl)(*LocalVarDecl,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 pres,known:=sourcewritervec.Map(f.Pres,func(v Exp)(Exp,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 posts,known:=sourcewritervec.Map(f.Posts,func(v Exp)(Exp,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 body,known:=sourceMethodBodyMap(f.Body,rewrite);if !known{return nil,false}
 mapped:=ScopedSourceDefaultMethodFields{Args:args,Returns:returns,Pres:pres,Posts:posts,Body:body}
 same,known:=sourceDefaultMethodChildrenEqual(x,f,mapped,equal);if !known{return nil,false};if same{return x,true}
 _=RewritableObj.primaryConstructors(x)
 meta:=x.GetMetadata();if len(meta)!=3{return nil,false}
 pos,ok:=meta[0].(Position);if !ok{return nil,false}
 info,ok:=meta[1].(Info);if !ok{return nil,false}
 trafo,ok:=meta[2].(ErrorTrafo);if !ok{return nil,false}
 return ScopedSourceNewDefaultMethod(x.name,mapped,pos,info,trafo)
}
func sourceLibraryMethodReadChildren(x *Method)(ScopedSourceLibraryMethodFields,bool){
 var no ScopedSourceLibraryMethodFields
 f,known:=ScopedSourceLibraryMethodFieldsOf(x);if !known{return no,false}
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name){return no,false}
 if !sourceProgramMetadataSlot(c[1],x.formalArgs,f.Args){return no,false}
 if !sourceProgramMetadataSlot(c[2],x.formalReturns,f.Returns){return no,false}
 if !sourceProgramMetadataSlot(c[3],x.pres,f.Pres){return no,false}
 if !sourceProgramMetadataSlot(c[4],x.posts,f.Posts){return no,false}
 if !sourceMethodBodySlot(c[5],f.Body){return no,false}
 return f,true
}
func sourceLibraryMethodChildrenEqual(x *Method,f,mapped ScopedSourceLibraryMethodFields,equal func(Node,Node)(bool,bool))(bool,bool){
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name){return false,false}
 same,known:=SourceCauseStringEqual(x.name,x.name);if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[1],x.formalArgs,f.Args){return false,false}
 same,known=sourcewriterlist.Equal(f.Args,mapped.Args,func(a,b *LocalVarDecl)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[2],x.formalReturns,f.Returns){return false,false}
 same,known=sourcewriterlist.Equal(f.Returns,mapped.Returns,func(a,b *LocalVarDecl)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[3],x.pres,f.Pres){return false,false}
 same,known=sourcewriterlist.Equal(f.Pres,mapped.Pres,func(a,b Exp)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[4],x.posts,f.Posts){return false,false}
 same,known=sourcewriterlist.Equal(f.Posts,mapped.Posts,func(a,b Exp)(bool,bool){return equal(a,b)});if !known||!same{return same,known}
 if !sourceMethodBodySlot(c[5],f.Body){return false,false}
 return sourceMethodBodyEqual(f.Body,mapped.Body,equal)
}
func ScopedSourceRewriteLibraryMethodChildren(x *Method,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Method,bool){
 f,known:=sourceLibraryMethodReadChildren(x);if !known||rewrite==nil||equal==nil{return nil,false}
 args,known:=sourcewriterlist.MapQualified(f.Args,func(v *LocalVarDecl)(*LocalVarDecl,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 returns,known:=sourcewriterlist.MapQualified(f.Returns,func(v *LocalVarDecl)(*LocalVarDecl,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 pres,known:=sourcewriterlist.MapQualified(f.Pres,func(v Exp)(Exp,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 posts,known:=sourcewriterlist.MapQualified(f.Posts,func(v Exp)(Exp,bool){return sourceCallableRewriteValue(v,rewrite)});if !known{return nil,false}
 body,known:=sourceMethodBodyMap(f.Body,rewrite);if !known{return nil,false}
 mapped:=ScopedSourceLibraryMethodFields{Args:args,Returns:returns,Pres:pres,Posts:posts,Body:body}
 same,known:=sourceLibraryMethodChildrenEqual(x,f,mapped,equal);if !known{return nil,false};if same{return x,true}
 _=RewritableObj.primaryConstructors(x)
 meta:=x.GetMetadata();if len(meta)!=3{return nil,false}
 pos,ok:=meta[0].(Position);if !ok{return nil,false}
 info,ok:=meta[1].(Info);if !ok{return nil,false}
 trafo,ok:=meta[2].(ErrorTrafo);if !ok{return nil,false}
 return NewScopedSourceLibraryMethod(x.name,mapped,x.sourceLibraryMethod.canonicalVector,pos,info,trafo)
}
