// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original PredicateInstancePlugin.scala69–76 Function preserves
// actual Vector formalArgs, separately created List pre/post, None.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourcePIMixedFunctionOwner struct{
 self *Function;name string;typ Type
 args sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
 pres,posts sourcewriterlist.List[Exp]
 body sourceoption.Option[Exp]
 scope sourcewritervec.SourceWriterEffectVector[Declaration]
}
func sourceNewPIMixedFunction(name string,typ Type,args sourcewritervec.SourceWriterEffectVector[*LocalVarDecl],pres,posts sourcewriterlist.List[Exp],body sourceoption.Option[Exp],pos Position,info Info,errT ErrorTrafo)(*Function,bool){
 if !sourcePureFunctionNodeOwned(typ)||!args.Known()||!pres.Known()||!posts.Known()||!body.Known()||pres.Len()!=1||!posts.IsEmpty()||!body.IsEmpty(){return nil,false}
 if !sourcePureFunctionNodeOwned(sourcewriterlist.Head(pres)){return nil,false}
 for i:=0;i<args.Len();i++{if !sourcePureFunctionNodeOwned(args.At(i)){return nil,false}}
 // Original eager scope is the same source formalArgs Vector
 // covariantly viewed as declarations, not a recreated List.
 x:=NewFunction(name,args.Values(),typ,pres.Values(),posts.Values(),sourceFrontendNativeOption(body),pos,info,errT)
 scope,k:=sourcewritervec.CovariantView[*LocalVarDecl,Declaration](args);if !k{return nil,false}
 x.sourcePIMixedFunction=&sourcePIMixedFunctionOwner{x,name,typ,args,pres,posts,body,scope}
 _,k=sourcePIMixedFunctionFields(x);return x,k
}
func sourcePIMixedFunctionFields(x *Function)(*sourcePIMixedFunctionOwner,bool){
 if x==nil||x.sourcePIMixedFunction==nil||x.Self()!=x||x.sourceGlobalFunction!=nil||x.sourcePureFunction!=nil||x.sourceLibraryFunction!=nil||x.sourceParsedFunctionSignature!=nil{return nil,false}
 o:=x.sourcePIMixedFunction
 if o.self!=x||o.name!=x.name||o.typ!=x.typ||!sourcePureFunctionNodeOwned(o.typ)||!SourceDomainSeqVector(o.args).matches(x.formalArgs)||!sourceProgramListMatches(o.pres,x.pres)||!sourceProgramListMatches(o.posts,x.posts)||!sourceFrontendOptionMatches(o.body,x.body)||!SourceDomainSeqVector(o.scope).matches(x.scopedDecls){return nil,false}
 same,k:=sourcewritervec.Same(o.args,o.scope);if !k||!same||o.pres.Len()!=1||!o.posts.IsEmpty()||!o.body.IsEmpty(){return nil,false}
 return o,true
}
