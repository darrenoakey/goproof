// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala170–171 actual parsed DomainFunc signature.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
func(x *Translator)sourceTranslateDomainFunctionSignature(p PMember,d *PDomainFunction,name string)*DomainFunc{
 o,known:=sourcePDomainFunctionFields(d);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed DomainFunc fields"})}
 // Extractor captures typ/unique/interpretation before formalArgs.map.
 typ:=d.resultType
 args,known:=sourcePDomainFunctionArgs(d);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed DomainFunc formalArgs"})}
 mapped,known:=sourcewriterlist.MapQualified(args,func(a PAnyFormalArgDecl)(sourceParsedDomainFuncArg,bool){
    // Source PDomainFunction's actual selected formal argument class.
    f,ok:=a.(*PDomainFunctionArg);if !ok||f.sourceDomainArg==nil{return nil,false}
    decl:=x.sourceLiftDomainArg(f)
    result,ok:=decl.(sourceParsedDomainFuncArg);return result,ok&&sourceParsedDomainFuncArgOwned(result)
 })
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed DomainFunc args map"})}
 resultType:=x.Ttyp(typ)
 unique:=o.unique.IsDefined()
 interpretation:=sourceoption.None[string]()
 if o.interpretation.IsDefined(){interpretation=sourceoption.Some(o.interpretation.Get().I().Str())}
 // Actual second list: position, annotation info, domain name.
 pos:=TranslatorObj.LiftWhere(d)
 info:=TranslatorObj.ToInfo(p.Annotations(),d)
 domainName:=d.Domain().Idndef().Name()
 result,known:=NewScopedSourceParsedDomainFunc(name,mapped,resultType,unique,interpretation,pos,info,domainName,NoTrafos)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed DomainFunc constructor"})}
 return result
}
