// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala100–105,164–177 actual partial Domain signature null
// functions/axioms and later full explicit named copy.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceParsedDomainSignatureOwner struct{
 self *Domain
 name string
 typVars sourcewriterlist.List[*TypeVar]
 interpretations sourceoption.Option[*sourceInterpretationMap]
}
func sourceParsedDomainSignatureMarked(d *Domain)bool{return d!=nil&&d.sourceParsedDomainSignature!=nil}
func sourceParsedDomainSignatureFields(d *Domain)(*sourceParsedDomainSignatureOwner,bool){
 if !sourceParsedDomainSignatureMarked(d)||d.Self()!=d||ScopedSourceDomainListMarked(d)||ScopedSourceDomainVectorMarked(d)||ScopedSourceDomainMixedMarked(d){return nil,false}
 o:=d.sourceParsedDomainSignature
 if o.self!=d||o.name!=d.name||d.functions!=nil||d.axioms!=nil||!sourceProgramListMatches(o.typVars,d.typVars)||!sourceInterpretationOptionMatches(d.interpretations,o.interpretations){return nil,false}
 return o,true
}
func(x *Translator)sourceTranslateDomainSignature(p PMember,d *PDomain,name string)*Domain{
 o,known:=sourcePDomainFields(d);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain signature fields"})}
 // Actual typVars.map(_.inner.toSeq.map(TypeVar)).getOrElse(Nil).
 mapped:=sourceoption.None[sourcewriterlist.List[*TypeVar]]()
 if o.typVars.IsDefined(){
    vars,known:=sourcePDelimitedToSeq(o.typVars.Get().Inner());if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain signature type variables"})}
    mapped=sourceoption.Some(sourcewriterlist.Map(vars,func(t *PTypeVarDecl)*TypeVar{return NewTypeVar(t.Idndef().Name())}))
 }
 typVars:=sourcewriterlist.Nil[*TypeVar]();if mapped.IsDefined(){typVars=mapped.Get()}
 // Original interpretations.map at this independent later argument.
 interp,known:=sourceParsedDomainInterpretationOption(o.interpretations);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain signature interpreted map"})}
 native,known:=sourceInterpretationOptionNative(interp);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain signature interpreted projection"})}
 pos:=TranslatorObj.LiftWhere(d)
 info:=TranslatorObj.ToInfo(p.Annotations(),d)
 // Original actual null functions and axioms, distinct from Nil; no
 // source full Domain constructor or empty list fabricated.
 result:=NewDomain(name,nil,nil,typVars.Values(),native,pos,info,NoTrafos)
 result.sourceParsedDomainSignature=&sourceParsedDomainSignatureOwner{result,name,typVars,interp}
 if _,known:=sourceParsedDomainSignatureFields(result);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain signature result"})}
 return result
}
func(x *Translator)sourceTranslateDomain(pd *PDomain)*Domain{
 parsed,known:=sourcePDomainFields(pd);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain full fields"})}
 d:=x.findDomain(pd.Idndef())
 signature,known:=sourceParsedDomainSignatureFields(d);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain signature lookup"})}
 // Actual named copy explicit functions then axioms then interpretations.
 funcs,known:=sourcePDomainFuncs(pd);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain funcs"})}
 mappedFuncs:=sourcewriterlist.Map(funcs,func(f *PDomainFunction)*DomainFunc{return x.findDomainFunction(f.Idndef())})
 axioms,known:=sourcePDomainAxioms(pd);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain axioms"})}
 mappedAxioms:=sourcewriterlist.Map(axioms,x.translate4)
 // Original independent second interpretation.map callback, not the
 // signature's previously computed result Map.
 interp,known:=sourceParsedDomainInterpretationOption(parsed.interpretations);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain interpreted map"})}
 // Original default name and typVars from the captured signature.
 result,known:=sourceNewListDomainWithInterpretation(d.Name(),ScopedSourceDomainListFields{Functions:mappedFuncs,Axioms:mappedAxioms,TypVars:signature.typVars},interp,d.Pos(),d.Info(),d.ErrT())
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain full constructor"})}
 x.memberUpdate(d.Name(),result);return result
}
