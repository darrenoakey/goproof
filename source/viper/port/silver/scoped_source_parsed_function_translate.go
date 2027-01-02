// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Actual Translator.scala127–138/168–169 Function signature null
// contracts/body and subsequent original named copy with List fields.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
type sourceParsedFunctionSignatureOwner struct{
 self *Function
 name string
 typ Type
 args sourcewriterlist.List[*LocalVarDecl]
 scope sourcewriterlist.List[Declaration]
}
func sourceParsedFunctionSignatureMarked(x *Function)bool{return x!=nil&&x.sourceParsedFunctionSignature!=nil}
func sourceParsedFunctionSignatureFields(x *Function)(*sourceParsedFunctionSignatureOwner,bool){
 if !sourceParsedFunctionSignatureMarked(x)||x.Self()!=x||ScopedSourceLibraryFunctionMarked(x)||ScopedSourcePureFunctionMarked(x)||ScopedSourceGlobalFunctionMarked(x){return nil,false}
 o:=x.sourceParsedFunctionSignature
 if o.self!=x||o.name!=x.name||o.typ!=x.typ||!sourcePureFunctionNodeOwned(o.typ)||x.pres!=nil||x.posts!=nil||!x.body.IsEmpty()||!sourceProgramListMatches(o.args,x.formalArgs)||!sourceProgramListMatches(o.scope,x.scopedDecls){return nil,false}
 same,known:=sourcewriterlist.Same(o.args,o.scope);return o,known&&same
}
func(x *Translator)sourceTranslateFunctionSignature(p PMember,f *PFunction,name string)*Function{
 o,known:=sourcePFunctionFields(f);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function signature fields"})}
 typ:=f.resultType // original extractor
 args,known:=sourceParsedFormalArgs(o.args);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function args"})}
 mapped:=sourcewriterlist.Map(args,x.LiftArgDecl)
 resultType:=x.Ttyp(typ)
 pos:=TranslatorObj.LiftWhere(f);info:=TranslatorObj.ToInfo(p.Annotations(),f)
 // Original null pres,posts,body are not source Nil/None. Native
 // projections only, signature-specific source marker.
 result:=NewFunction(name,mapped.Values(),resultType,nil,nil,rt.None[Exp](),pos,info,NoTrafos)
 scope,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](mapped);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function signature scope"})}
 result.sourceParsedFunctionSignature=&sourceParsedFunctionSignatureOwner{result,name,resultType,mapped,scope}
 if _,known:=sourceParsedFunctionSignatureFields(result);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function signature result"})}
 return result
}
func(x *Translator)sourceTranslateFunction(pf *PFunction)*Function{
 o,known:=sourcePFunctionFields(pf);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function full fields"})}
 f:=x.findFunction(pf.Idndef());signature,known:=sourceParsedFunctionSignatureFields(f);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function signature lookup"})}
 var postType *DependencyType
 if o.body.IsDefined(){postType=ImplicitPostcondition.AsDepType()}else{postType=ExplicitPostcondition.AsDepType()}
 pres,known:=sourcePSpecsToSeq(o.pres);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function pres"})}
 mappedPres:=sourcewriterlist.Map(pres,func(p *PSpecification)Exp{return x.Exp2(p.E(),rt.Some(Precondition.AsDepType()))})
 posts,known:=sourcePSpecsToSeq(o.posts);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function posts"})}
 mappedPosts:=sourcewriterlist.Map(posts,func(p *PSpecification)Exp{return x.Exp2(p.E(),rt.Some(postType))})
 // Original body.map(_.e.inner) followed by distinct map(exp).
 inner:=sourceoption.None[PExp]();if o.body.IsDefined(){inner=sourceoption.Some(o.body.Get().E().Inner())}
 body:=sourceoption.None[Exp]();if inner.IsDefined(){body=sourceoption.Some(x.Exp2(inner.Get(),rt.Some(FunctionBody.AsDepType())))}
 result,known:=NewScopedSourceLibraryFunction(f.Name(),signature.typ,ScopedSourceLibraryFunctionFields{Args:signature.args,Pres:mappedPres,Posts:mappedPosts,Body:body},f.Pos(),f.Info(),f.ErrT())
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function full constructor"})}
 x.memberUpdate(f.Name(),result);return result
}
