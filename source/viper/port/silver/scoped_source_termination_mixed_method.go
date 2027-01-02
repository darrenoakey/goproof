// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Program.scala404–432 Method actual Vector formal args and
// independent retained contracts/returns, selected parsed List body
// of MethodCheck/FunctionCheck. Original eager scope concatenations.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceTerminationMethodFieldsValue struct{
 args,returns SourceDomainSeq[*LocalVarDecl]
 pres,posts SourceDomainSeq[Exp]
 body sourceoption.Option[*Seqn]
}
type sourceTerminationMethodOwner struct{
 self *Method;name string;fields sourceTerminationMethodFieldsValue
 scope sourcewritervec.SourceWriterEffectVector[Declaration]
 check SourceDomainSeq[*ConsistencyError]
 returnCheck sourcewriterlist.List[*ConsistencyError]
}
func sourceTerminationMethodInputs(f sourceTerminationMethodFieldsValue)bool{
 if !f.args.vector.Known()||!f.args.known()||!f.returns.known()||!f.pres.known()||!f.posts.known()||!f.body.Known()||f.body.IsEmpty(){return false}
 if f.returns.list.Known(){
    // Generated FunctionCheck Method has actual Nil returns/posts,
    // preconditions original Vector or literal Nil.
    if !f.returns.list.IsEmpty()||!f.posts.list.Known()||!f.posts.list.IsEmpty()||(f.pres.list.Known()&&!f.pres.list.IsEmpty()){return false}
 }else if !f.pres.vector.Known()||!f.posts.vector.Known(){return false}
 for _,v:=range []SourceDomainSeq[*LocalVarDecl]{f.args,f.returns}{if !sourceLibrarySeqForall(v,func(d *LocalVarDecl)bool{return sourcePureFunctionNodeOwned(d)}){return false}}
 for _,v:=range []SourceDomainSeq[Exp]{f.pres,f.posts}{if !sourceLibrarySeqForall(v,sourcePureFunctionNodeOwnedExp){return false}}
 _,k:=sourceParsedSeqnFieldsOf(f.body.Get());return k
}
func sourceNewTerminationMethod(name string,f sourceTerminationMethodFieldsValue,pos Position,info Info,errT ErrorTrafo)(*Method,bool){
 if !sourceTerminationMethodInputs(f){return nil,false}
 // No ordinary NewMethod: that would eagerly traverse native labels
 // separately before the actual source operation.
 x:=&Method{name:name,formalArgs:f.args.values(),formalReturns:f.returns.values(),pres:f.pres.values(),posts:f.posts.values(),body:sourceFrontendNativeOption(f.body)}
 x.pos,x.info,x.errT=pos,info,errT;x.InitSelf(x)
 args,k:=sourceDomainCovariant[*LocalVarDecl,Declaration](f.args);if !k{return nil,false}
 returns,k:=sourceDomainCovariant[*LocalVarDecl,Declaration](f.returns);if !k{return nil,false}
 scope,k:=sourceDomainConcat(args,returns);if !k||!scope.vector.Known(){return nil,false}
 // Original first concat completes before independent labels def.
 labels,k:=sourceMethodLabelsSource(f.body.Get());if !k{return nil,false}
 declared,k:=sourcewriterlist.CovariantView[*Label,Declaration](labels);if !k{return nil,false}
 scope,k=sourceDomainConcat(scope,SourceDomainSeqList(declared));if !k||!scope.vector.Known(){return nil,false}
 x.scopedDecls=scope.vector.Values()
 x.sourceTerminationMethod=&sourceTerminationMethodOwner{self:x,name:name,fields:f,scope:scope.vector}
 _,k=sourceTerminationMethodFields(x);return x,k
}
func sourceTerminationMethodFields(x *Method)(*sourceTerminationMethodOwner,bool){
 if x==nil||x.Self()!=x||x.sourceTerminationMethod==nil||x.sourceParsedMethod!=nil||x.sourceLibraryMethod!=nil||x.sourceDefaultMethod!=nil||x.sourceOutlineVectors!=nil{return nil,false}
 o:=x.sourceTerminationMethod;f:=o.fields
 if o.self!=x||o.name!=x.name||!sourceTerminationMethodInputs(f)||!f.args.matches(x.formalArgs)||!f.returns.matches(x.formalReturns)||!f.pres.matches(x.pres)||!f.posts.matches(x.posts)||!sourceFrontendOptionMatches(f.body,x.body)||!SourceDomainSeqVector(o.scope).matches(x.scopedDecls){return nil,false}
 if !sourcewritervec.SameCanonical(f.args.vector,o.scope){return nil,false}
 return o,true
}
func sourceTerminationMethodProjection(x *Method)([]any,bool){
 if _,k:=sourceTerminationMethodFields(x);!k{return nil,false}
 // Private compatibility projection only for original retained
 // source child lazy correspondence, no generic product dispatch.
 return []any{x.name,x.formalArgs,x.formalReturns,x.pres,x.posts,x.body},true
}
func sourceTerminationMethodBodyOrAssume(x *Method)(*Seqn,bool){
 o,k:=sourceTerminationMethodFields(x);if !k{return nil,false}
 return x.bodyOrAssume.GetQualified(func()(*Seqn,bool){return o.fields.body.Get(),true},func(v *Seqn)bool{return v==o.fields.body.Get()})
}
