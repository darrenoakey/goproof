// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ParseAst.scala1588–1599/1701 and actual FastParser DomainFunctionDecl
// selected original parsed Option and retained formalArgs covariance.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourcePDomainFunctionOwner struct{
 self *PDomainFunction
 unique sourceoption.Option[*PReserved]
 interpretation sourceoption.Option[*PDomainFunctionInterpretation]
 args *PGrouped[*PDelimited[*PDomainFunctionArg,*PReserved]]
 inner *PDelimited[*PDomainFunctionArg,*PReserved]
}
func sourcePDomainFunctionFields(x *PDomainFunction)(*sourcePDomainFunctionOwner,bool){
 if x==nil||x.Self()!=x||x.sourceDomainFunction==nil{return nil,false}
 o:=x.sourceDomainFunction
 if o.self!=x||!sourcePDelimitedOptionMatches(x.unique,o.unique)||!sourcePDelimitedOptionMatches(x.interpretation,o.interpretation)||!sourcePDelimitedRef(x.args,o.args)||o.args.Inner()!=o.inner{return nil,false}
 if _,known:=sourcePDelimitedFields(o.inner);!known{return nil,false}
 return o,true
}
func sourcePDomainFunctionArgs(x *PDomainFunction)(sourcewriterlist.List[PAnyFormalArgDecl],bool){
 var no sourcewriterlist.List[PAnyFormalArgDecl];o,known:=sourcePDomainFunctionFields(x);if !known{return no,false}
 args,known:=sourcePDelimitedToSeq(o.args.Inner());if !known{return no,false}
 return sourcewriterlist.CovariantView[*PDomainFunctionArg,PAnyFormalArgDecl](args)
}
func sourceParserDomainFunctionDecl(b *FastParserBase)fastparse.P[func(*PAnnotationsPosition)*PDomainFunction]{
 type parts=rt.Tuple3[sourceoption.Option[*PReserved],DomainFunctionSignatureParts,sourceoption.Option[*PDomainFunctionInterpretation]]
 return fastparse.Map(fastparse.Def("domainFunctionDecl",func()fastparse.P[parts]{
    return fpSeq3(fastparse.Map(fastparse.Opt(b.reservedKw(Unique)),sourceParserOption[*PReserved]),b.DomainFunctionSignature(),fastparse.Map(fastparse.Opt(b.DomainFunctionInterpretation()),sourceParserOption[*PDomainFunctionInterpretation]))
 }),func(t parts)func(*PAnnotationsPosition)*PDomainFunction{
    return func(ap *PAnnotationsPosition)*PDomainFunction{
        s:=t.F2
        x:=NewPDomainFunction(ap.Annotations(),sourcePDelimitedProjection(t.F1),s.F1,s.F2,s.F3,s.F4,s.F5,sourcePDelimitedProjection(t.F3),ap.Pos())
        sourceBindParsedAnnotations(x,ap)
        x.sourceDomainFunction=&sourcePDomainFunctionOwner{x,t.F1,t.F3,s.F3,s.F3.Inner()}
        if _,known:=sourcePDomainFunctionFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed DomainFunction fields"})}
        return x
    }
 })
}
