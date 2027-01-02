// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ParseAst.scala308–310/Translator.scala711–715 and actual FastParser
// DomainFunctionArg named and unnamed Option fields.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
)
type sourcePDomainArgOwner struct{
 self *PDomainFunctionArg
 name sourceoption.Option[*PIdnDef]
 colon sourceoption.Option[*PReserved]
 typ PType
}
func sourcePDomainArgFields(x *PDomainFunctionArg)(*sourcePDomainArgOwner,bool){
 if x==nil||x.Self()!=x||x.sourceDomainArg==nil{return nil,false}
 o:=x.sourceDomainArg
 if o.self!=x||!sourcePDelimitedRef(o.typ,x.typ)||!sourcePDelimitedOptionMatches(x.name,o.name)||!sourcePDelimitedOptionMatches(x.c,o.colon){return nil,false}
 return o,true
}
func newSourcePDomainArg(name sourceoption.Option[*PIdnDef],colon sourceoption.Option[*PReserved],typ PType,pos Pos)*PDomainFunctionArg{
 x:=NewPDomainFunctionArg(sourcePDelimitedProjection(name),sourcePDelimitedProjection(colon),typ,pos)
 x.sourceDomainArg=&sourcePDomainArgOwner{x,name,colon,typ}
 if _,known:=sourcePDomainArgFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed DomainFunctionArg fields"})}
 return x
}
func sourceParserDomainArg(b *FastParserBase)fastparse.P[*PDomainFunctionArg]{
 return fastparse.Def("domainFunctionArg",func()fastparse.P[*PDomainFunctionArg]{
    return fastparse.Alt(fastparse.Map(b.IdnTypeBinding(),func(d *PIdnTypeBinding)*PDomainFunctionArg{
        name:=sourceoption.Some(d.Idndef());colon:=sourceoption.Some(d.C());typ:=d.Typ()
        return newSourcePDomainArg(name,colon,typ,d.Pos())
    }),b.pos(fastparse.Map(b.Typ(),func(t PType)PosFunc[*PDomainFunctionArg]{
        return func(pos Pos)*PDomainFunctionArg{return newSourcePDomainArg(sourceoption.None[*PIdnDef](),sourceoption.None[*PReserved](),t,pos)}
    })))
 })
}
func(x *Translator)sourceLiftDomainArg(f *PDomainFunctionArg)AnyLocalVarDecl{
 o,known:=sourcePDomainArgFields(f);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFunctionArg translation"})}
 // Original case extractor captures typ before actual name/type callbacks.
 typ:=o.typ
 if o.name.IsDefined(){
    id:=o.name.Get()
    name:=id.Name();result:=x.Ttyp(typ)
    return NewLocalVarDecl(name,result,TranslatorObj.LiftWhere(id),NoInfo,NoTrafos)
 }
 result:=x.Ttyp(typ)
 return NewUnnamedLocalVarDecl(result,TranslatorObj.LiftWhere(typ),NoInfo,NoTrafos)
}
