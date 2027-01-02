// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Rewritable.withChildren changed primary constructor
// and independent metadata, selected Termination Program/callables.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationChangedConstructor(n Node,mapped sourcewriterlist.List[any])(Node,bool){
 if !mapped.Known(){return nil,false}
 if x,k:=n.(DecreasesClause);k{return sourceTerminationMeasureChanged(x,mapped)}
 if x,k:=n.(*PredicateInstance);k{
   if _,k:=sourcePredicateInstanceFields(x);!k||mapped.Len()!=2{return nil,false}
   _=RewritableObj.primaryConstructors(x)
   initial:=sourcewriterlist.Nil[any]();if !initial.IsEmpty(){return nil,false}
   raw:=x.GetMetadata();if len(raw)!=3{return nil,false}
   pos,k:=raw[0].(Position);if !k{return nil,false};info,k:=raw[1].(Info);if !k{return nil,false};errT,k:=raw[2].(ErrorTrafo);if !k{return nil,false}
   metadata:=sourcewriterlist.Literal[any](pos,info,errT)
   all:=sourcewriterlist.Concat(mapped,metadata);a:=all.Values();if len(a)!=5{return nil,false}
   name,k:=a[0].(string);if !k{return nil,false};args,k:=a[1].(sourcewriterlist.List[Exp]);if !k{return nil,false}
   return sourceNewPredicateInstance(name,args,pos,info,errT)
 }
 switch n.(type){case *Program,*Function,*Method:default:return sourceRefuteChangedConstructor(n,mapped)}
 if mapped.Len()!=6{return nil,false}
 // Original mirror lookup before initial empty second-list; then
 // actual Node metadata and primary ++ second-list concatenation.
 _=RewritableObj.primaryConstructors(n)
 initial:=sourcewriterlist.Nil[any]()
 if !initial.IsEmpty(){return nil,false}
 m,ok:=n.(interface{GetMetadata()[]any});if !ok{return nil,false}
 raw:=m.GetMetadata();if len(raw)!=3{return nil,false}
 pos,ok:=raw[0].(Position);if !ok{return nil,false}
 info,ok:=raw[1].(Info);if !ok{return nil,false}
 errT,ok:=raw[2].(ErrorTrafo);if !ok{return nil,false}
 metadata:=sourcewriterlist.Literal[any](pos,info,errT)
 all:=sourcewriterlist.Concat(mapped,metadata)
 a:=all.Values();if len(a)!=9{return nil,false}
 switch n.(type){
 case *Program:
   domains,k:=a[0].(sourcewriterlist.List[*Domain]);if !k{return nil,false}
   fields,k:=a[1].(sourcewriterlist.List[*Field]);if !k{return nil,false}
   funcs,k:=a[2].(sourcewriterlist.List[*Function]);if !k{return nil,false}
   preds,k:=a[3].(sourcewriterlist.List[*Predicate]);if !k{return nil,false}
   methods,k:=a[4].(sourcewriterlist.List[*Method]);if !k{return nil,false}
   exts,k:=a[5].(sourcewriterlist.List[ExtensionMember]);if !k{return nil,false}
   return NewScopedSourceProgram(ScopedSourceProgramFields{Domains:domains,Fields:fields,Functions:funcs,Predicates:preds,Methods:methods,Extensions:exts},pos,info,errT)
 case *Function:
   name,k:=a[0].(string);if !k{return nil,false};typ,k:=a[2].(Type);if !k{return nil,false}
   body,k:=a[5].(sourceoption.Option[Exp]);if !k{return nil,false}
   if args,k:=a[1].(sourcewriterlist.List[*LocalVarDecl]);k{
      pres,k:=a[3].(sourcewriterlist.List[Exp]);if !k{return nil,false};posts,k:=a[4].(sourcewriterlist.List[Exp]);if !k{return nil,false}
      return NewScopedSourceLibraryFunction(name,typ,ScopedSourceLibraryFunctionFields{Args:args,Pres:pres,Posts:posts,Body:body},pos,info,errT)
   }
   args,k:=a[1].(sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]);if !k{return nil,false}
   pres,k:=a[3].(sourcewritervec.SourceWriterEffectVector[Exp]);if !k{return nil,false};posts,k:=a[4].(sourcewritervec.SourceWriterEffectVector[Exp]);if !k{return nil,false}
   return ScopedSourceNewPureFunction(name,typ,ScopedSourcePureFunctionFields{Args:args,Pres:pres,Posts:posts,Body:body},pos,info,errT)
 case *Method:
   name,k:=a[0].(string);if !k{return nil,false};body,k:=a[5].(sourceoption.Option[*Seqn]);if !k{return nil,false}
   if m,k:=n.(*Method);k&&m.sourceTerminationMethod!=nil{
      if _,k:=sourceTerminationMethodFields(m);!k{return nil,false}
      args,k:=sourcePIMemberSeq[*LocalVarDecl](a[1]);if !k{return nil,false}
      returns,k:=sourcePIMemberSeq[*LocalVarDecl](a[2]);if !k{return nil,false}
      pres,k:=sourcePIMemberSeq[Exp](a[3]);if !k{return nil,false}
      posts,k:=sourcePIMemberSeq[Exp](a[4]);if !k{return nil,false}
      return sourceNewTerminationMethod(name,sourceTerminationMethodFieldsValue{args:args,returns:returns,pres:pres,posts:posts,body:body},pos,info,errT)
   }
   if args,k:=a[1].(sourcewriterlist.List[*LocalVarDecl]);k{
      returns,k:=a[2].(sourcewriterlist.List[*LocalVarDecl]);if !k{return nil,false}
      pres,k:=a[3].(sourcewriterlist.List[Exp]);if !k{return nil,false};posts,k:=a[4].(sourcewriterlist.List[Exp]);if !k{return nil,false}
      return newSourceParsedMethod(name,ScopedSourceLibraryMethodFields{Args:args,Returns:returns,Pres:pres,Posts:posts,Body:body},false,pos,info,errT)
   }
   args,k:=a[1].(sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]);if !k{return nil,false}
   returns,k:=a[2].(sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]);if !k{return nil,false}
   pres,k:=a[3].(sourcewritervec.SourceWriterEffectVector[Exp]);if !k{return nil,false};posts,k:=a[4].(sourcewritervec.SourceWriterEffectVector[Exp]);if !k{return nil,false}
   return ScopedSourceNewDefaultMethod(name,ScopedSourceDefaultMethodFields{Args:args,Returns:returns,Pres:pres,Posts:posts,Body:body},pos,info,errT)
 }
 return nil,false
}
