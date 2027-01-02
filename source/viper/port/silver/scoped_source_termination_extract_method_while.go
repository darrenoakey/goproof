// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationPlugin.scala331–355 and TerminationASTExtension
// appendToMethod/appendToWhile actual selected source families.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceTerminationMethodContracts struct{pres,posts SourceDomainSeq[Exp]}
func sourceTerminationMethodContractsOf(m *Method)(sourceTerminationMethodContracts,bool){
 if m!=nil&&m.sourceTerminationMethod!=nil{o,k:=sourceTerminationMethodFields(m);if !k{return sourceTerminationMethodContracts{},false};return sourceTerminationMethodContracts{o.fields.pres,o.fields.posts},true}
 if ScopedSourceDefaultMethodMarked(m){f,k:=ScopedSourceDefaultMethodFieldsOf(m);return sourceTerminationMethodContracts{SourceDomainSeqVector(f.Pres),SourceDomainSeqVector(f.Posts)},k}
 if ScopedSourceLibraryMethodMarked(m){f,k:=ScopedSourceLibraryMethodFieldsOf(m);return sourceTerminationMethodContracts{SourceDomainSeqList(f.Pres),SourceDomainSeqList(f.Posts)},k}
 o,k:=sourceParsedMethodFields(m);if !k||o.partial{return sourceTerminationMethodContracts{},false}
 return sourceTerminationMethodContracts{SourceDomainSeqList(o.fields.Pres),SourceDomainSeqList(o.fields.Posts)},true
}
func sourceTerminationMethodCopy(m *Method,pres,posts SourceDomainSeq[Exp],metadataInfo func()Info)(*Method,bool){
 if !pres.known()||!posts.known()||metadataInfo==nil{return nil,false}
 name:=m.Name()
 fields,k:=sourceProgramMethodCallFields(m);if !k{return nil,false}
 if fields.args.list.Known()&&fields.returns.list.Known()&&pres.list.Known()&&posts.list.Known(){
    f:=ScopedSourceLibraryMethodFields{Args:fields.args.list,Returns:fields.returns.list,Pres:pres.list,Posts:posts.list,Body:fields.body}
    return newSourceParsedMethod(name,f,false,m.Pos(),metadataInfo(),m.ErrT())
 }
 if fields.args.vector.Known()&&fields.returns.vector.Known()&&pres.vector.Known()&&posts.vector.Known(){
    f:=ScopedSourceDefaultMethodFields{Args:fields.args.vector,Returns:fields.returns.vector,Pres:pres.vector,Posts:posts.vector,Body:fields.body}
    return ScopedSourceNewDefaultMethod(name,f,m.Pos(),metadataInfo(),m.ErrT())
 }
 return nil,false
}
func sourceTerminationAppendSpecMethod(spec *DecreasesSpecification,m *Method,format sourceDecreasesCommentString)(*Method,bool){
 if _,k:=sourceDecreasesSpecificationFields(spec);!k{return nil,false}
 info,k:=sourcePluginMakeInfoPair(spec,m.Info(),format);if !k{return nil,false}
 fields,k:=sourceTerminationMethodContractsOf(m);if !k{return nil,false}
 return sourceTerminationMethodCopy(m,fields.pres,fields.posts,func()Info{return info})
}
func sourceTerminationExtractMethod(x *TerminationPlugin,m *Method,format sourceDecreasesCommentString)(*Method,bool){
 fields,k:=sourceTerminationMethodContractsOf(m);if !k{return nil,false}
 pre,k:=sourceTerminationExtractSeq(x,fields.pres);if !k{return nil,false}
 fields,k=sourceTerminationMethodContractsOf(m);if !k{return nil,false}
 post,k:=sourceTerminationExtractSeq(x,fields.posts);if !k{return nil,false}
 modified,k:=sourceTerminationMethodCopy(m,pre.exps,post.exps,m.Info);if !k{return nil,false}
 specs:=sourcewriterlist.Literal[sourceoption.Option[*DecreasesSpecification]](pre.spec,post.spec)
 for rest:=specs;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
    spec:=sourcewriterlist.Head(rest)
    if spec.IsDefined(){modified,k=sourceTerminationAppendSpecMethod(spec.Get(),modified,format);if !k{return nil,false}}
 }
 return modified,true
}
func sourceTerminationWhileCopy(w *While,invs sourcewriterlist.List[Exp],metadataInfo func()Info)(*While,bool){
 if !invs.Known()||metadataInfo==nil{return nil,false}
 fields,k:=sourceParsedWhileFields(w);if !k{return nil,false}
 return newSourceParsedWhile(fields.cond,invs,fields.body,w.Pos(),metadataInfo(),w.ErrT())
}
func sourceTerminationExtractWhile(x *TerminationPlugin,w *While,format sourceDecreasesCommentString)(*While,bool){
 fields,k:=sourceParsedWhileFields(w);if !k{return nil,false}
 result,k:=sourceTerminationExtractSeq(x,SourceDomainSeqList(fields.invs));if !k||!result.exps.list.Known(){return nil,false}
 repeated,k:=sourceParsedWhileFields(w);if !k{return nil,false}
 same,k:=sourcewriterlist.Equal(result.exps.list,repeated.invs,func(a,b Exp)(bool,bool){return sourceProgramScopeNodeEqual(a,b,make(map[sourceParsedNodePair]bool))});if !k{return nil,false}
 modified:=w
 // Original only copy when extracted invariant sequence != w.invs.
 if !same{modified,k=sourceTerminationWhileCopy(w,result.exps.list,w.Info);if !k{return nil,false}}
 if result.spec.IsEmpty(){return modified,true}
 spec:=result.spec.Get()
 info,k:=sourcePluginMakeInfoPair(spec,modified.Info(),format);if !k{return nil,false}
 next,k:=sourceParsedWhileFields(modified);if !k{return nil,false}
 return sourceTerminationWhileCopy(modified,next.invs,func()Info{return info})
}
