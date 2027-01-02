// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala85–96,176–177 actual parsed Method signature
// null primary contracts/body and later actual named fields copy.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func(x *Translator)sourceTranslateMethodSignature(p PMember,pm *PMethod,name string)*Method{
 o,known:=sourcePMethodFields(pm);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method signature fields"})}
 args,known:=sourceParsedFormalArgs(o.args);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method args"})}
 mappedArgs:=sourcewriterlist.Map(args,x.LiftArgDecl)
 returns,known:=sourcePMethodReturns(pm);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method returns"})}
 mappedReturns:=sourcewriterlist.Map(returns,x.LiftReturnDecl)
 pos:=TranslatorObj.LiftWhere(pm);info:=TranslatorObj.ToInfo(p.Annotations(),pm)
 result,known:=newSourceParsedMethod(name,ScopedSourceLibraryMethodFields{Args:mappedArgs,Returns:mappedReturns},true,pos,info,NoTrafos)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method signature constructor"})};return result
}
func(x *Translator)sourceTranslateMethod(pm *PMethod)*Method{
 o,known:=sourcePMethodFields(pm);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method full fields"})}
 m:=x.findMethod(pm.Idndef());signature,known:=sourceParsedMethodFields(m);if !known||!signature.partial{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method signature lookup"})}
 // Original newBody = body.map(actualBody=>stmt(actualBody).asInstanceOf[Seqn])
 body:=sourceoption.None[*Seqn]()
 if o.body.IsDefined(){
    actual:=o.body.Get()
    translated:=rt.As[*Seqn](x.Stmt(actual))
    body=sourceoption.Some(translated)
 }
 var postType *DependencyType
 if o.body.IsDefined(){postType=ImplicitPostcondition.AsDepType()}else{postType=ExplicitPostcondition.AsDepType()}
 pres,known:=sourcePSpecsToSeq(o.pres);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method pres"})}
 mappedPres:=sourcewriterlist.Map(pres,func(p *PSpecification)Exp{return x.Exp2(p.E(),rt.Some(Precondition.AsDepType()))})
 posts,known:=sourcePSpecsToSeq(o.posts);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method posts"})}
 mappedPosts:=sourcewriterlist.Map(posts,func(p *PSpecification)Exp{return x.Exp2(p.E(),rt.Some(postType))})
 f:=signature.fields
 result,known:=newSourceParsedMethod(m.Name(),ScopedSourceLibraryMethodFields{Args:f.Args,Returns:f.Returns,Pres:mappedPres,Posts:mappedPosts,Body:body},false,m.Pos(),m.Info(),m.ErrT())
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method full constructor"})}
 x.memberUpdate(m.Name(),result);return result
}
