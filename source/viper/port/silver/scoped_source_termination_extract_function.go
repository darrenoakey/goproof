// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationPlugin.scala319–330 and TerminationASTExtension
// appendToFunction: actual selected retained source Seq family.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTerminationExtractSeq(x *TerminationPlugin,exps SourceDomainSeq[Exp])(*sourceTerminationExtracted,bool){
 if !exps.known(){return nil,false}
 check:=func(e Exp)bool{return sourceTerminationTupleExecute(x,e)}
 report:=func(e *ConsistencyError)bool{return sourceTerminationReportConsistency(x,e)}
 if exps.list.Known(){return sourceTerminationExtractList(exps.list,check,report)}
 return sourceTerminationExtractVector(exps.vector,check,report)
}
func sourceTerminationFunctionCopy(f *Function,pres,posts SourceDomainSeq[Exp],metadataInfo func()Info)(*Function,bool){
 if !pres.known()||!posts.known()||metadataInfo==nil{return nil,false}
 name:=f.Name()
 args,k:=sourceProgramFunctionFormalArgs(f);if !k{return nil,false}
 typ:=f.Typ()
 fields,k:=sourceFunctionContractFieldsOf(f);if !k{return nil,false}
 body:=fields.body
 // Original copy primary name,args,typ,pres,posts,body before
 // second-list f.pos, selected info and f.errT.
 if args.list.Known()&&pres.list.Known()&&posts.list.Known(){
    return NewScopedSourceLibraryFunction(name,typ,ScopedSourceLibraryFunctionFields{Args:args.list,Pres:pres.list,Posts:posts.list,Body:body},f.Pos(),metadataInfo(),f.ErrT())
 }
 if args.vector.Known()&&pres.vector.Known()&&posts.vector.Known(){
    return ScopedSourceNewPureFunction(name,typ,ScopedSourcePureFunctionFields{Args:args.vector,Pres:pres.vector,Posts:posts.vector,Body:body},f.Pos(),metadataInfo(),f.ErrT())
 }
 return nil,false
}
func sourceTerminationAppendSpecFunction(spec *DecreasesSpecification,f *Function,format sourceDecreasesCommentString)(*Function,bool){
 if _,k:=sourceDecreasesSpecificationFields(spec);!k{return nil,false}
 // Original appendToFunction computes newInfo independently before copy.
 info,k:=sourcePluginMakeInfoPair(spec,f.Info(),format);if !k{return nil,false}
 fields,k:=sourceFunctionContractFieldsOf(f);if !k{return nil,false}
 return sourceTerminationFunctionCopy(f,fields.pres,fields.posts,func()Info{return info})
}
func sourceTerminationExtractFunction(x *TerminationPlugin,f *Function,format sourceDecreasesCommentString)(*Function,bool){
 fields,k:=sourceFunctionContractFieldsOf(f);if !k{return nil,false}
 pre,k:=sourceTerminationExtractSeq(x,fields.pres);if !k{return nil,false}
 fields,k=sourceFunctionContractFieldsOf(f);if !k{return nil,false}
 post,k:=sourceTerminationExtractSeq(x,fields.posts);if !k{return nil,false}
 // Original first copy even if no decreases clauses.
 modified,k:=sourceTerminationFunctionCopy(f,pre.exps,post.exps,f.Info);if !k{return nil,false}
 specs:=sourcewriterlist.Literal[sourceoption.Option[*DecreasesSpecification]](pre.spec,post.spec)
 for rest:=specs;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
    spec:=sourcewriterlist.Head(rest)
    if spec.IsDefined(){modified,k=sourceTerminationAppendSpecFunction(spec.Get(),modified,format);if !k{return nil,false}}
 }
 return modified,true
}
