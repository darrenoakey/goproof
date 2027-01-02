// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ParseAst.scala1689–1695 selected PDomain fields and def
// typVarsSeq, funcs and axioms from actual parsed Delimited owners.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourcePDomainMembers = PGrouped[*PDelimited[PDomainMember,*ND[rt.Option[*PReserved]]]]
type sourcePDomainTypeVars = PGrouped[*PDelimited[*PTypeVarDecl,*PReserved]]
type sourcePDomainOwner struct{
 self *PDomain
 typVars sourceoption.Option[*sourcePDomainTypeVars]
 interpretations sourceoption.Option[*PDomainInterpretations]
 members *sourcePDomainMembers
 memberInner *PDelimited[PDomainMember,*ND[rt.Option[*PReserved]]]
 typeInner *PDelimited[*PTypeVarDecl,*PReserved]
}
func sourcePDomainFields(x *PDomain)(*sourcePDomainOwner,bool){
 if x==nil||x.Self()!=x||x.sourceDomain==nil{return nil,false}
 o:=x.sourceDomain
 if o.self!=x||!sourcePDelimitedRef(o.members,x.members)||o.members.Inner()!=o.memberInner||!sourcePDelimitedOptionMatches(x.typVars,o.typVars)||!sourcePDelimitedOptionMatches(x.interpretations,o.interpretations){return nil,false}
 if _,known:=sourcePDelimitedFields(o.memberInner);!known{return nil,false}
 if o.interpretations.IsDefined(){if _,known:=sourcePDomainInterpretationsFields(o.interpretations.Get());!known{return nil,false}}
 if o.typVars.IsDefined(){g:=o.typVars.Get();if g.Inner()!=o.typeInner{return nil,false};if _,known:=sourcePDelimitedFields(o.typeInner);!known{return nil,false}}else if o.typeInner!=nil{return nil,false}
 return o,true
}
func newSourcePDomain(ap *PAnnotationsPosition,k *PReserved,id *PIdnDef,typVars sourceoption.Option[*sourcePDomainTypeVars],interpretations sourceoption.Option[*PDomainInterpretations],members *sourcePDomainMembers)*PDomain{
 x:=NewPDomain(ap.Annotations(),k,id,sourcePDelimitedProjection(typVars),sourcePDelimitedProjection(interpretations),members,ap.Pos())
 sourceBindParsedAnnotations(x,ap)
 o:=&sourcePDomainOwner{self:x,typVars:typVars,interpretations:interpretations,members:members,memberInner:members.Inner()}
 if typVars.IsDefined(){o.typeInner=typVars.Get().Inner()}
 x.sourceDomain=o
 if _,known:=sourcePDomainFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Domain fields"})}
 return x
}
func sourcePDomainTypVars(x *PDomain)(sourcewriterlist.List[*PTypeVarDecl],bool){
 var no sourcewriterlist.List[*PTypeVarDecl]
 o,known:=sourcePDomainFields(x);if !known{return no,false}
 mapped:=sourceoption.None[sourcewriterlist.List[*PTypeVarDecl]]()
 if o.typVars.IsDefined(){v,known:=sourcePDelimitedToSeq(o.typVars.Get().Inner());if !known{return no,false};mapped=sourceoption.Some(v)}
 if mapped.IsEmpty(){return sourcewriterlist.Nil[*PTypeVarDecl](),true}
 return mapped.Get(),true
}
func sourcePDomainFuncs(x *PDomain)(sourcewriterlist.List[*PDomainFunction],bool){
 var no sourcewriterlist.List[*PDomainFunction];o,known:=sourcePDomainFields(x);if !known{return no,false}
 members,known:=sourcePDelimitedToSeq(o.members.Inner());if !known{return no,false}
 return sourcewriterlist.Collect(members,func(v PDomainMember)(*PDomainFunction,bool){f,ok:=v.(*PDomainFunction);return f,ok}),true
}
func sourcePDomainAxioms(x *PDomain)(sourcewriterlist.List[*PAxiom],bool){
 var no sourcewriterlist.List[*PAxiom];o,known:=sourcePDomainFields(x);if !known{return no,false}
 members,known:=sourcePDelimitedToSeq(o.members.Inner());if !known{return no,false}
 return sourcewriterlist.Collect(members,func(v PDomainMember)(*PAxiom,bool){f,ok:=v.(*PAxiom);return f,ok}),true
}
func sourceParserDomainDecl(b *FastParserBase)fastparse.P[func(*PReserved) func(*PAnnotationsPosition)*PDomain]{
 type head=rt.Tuple2[rt.Tuple2[*PIdnDef,sourceoption.Option[*sourcePDomainTypeVars]],sourceoption.Option[*PDomainInterpretations]]
 type parts=rt.Tuple2[head,*sourcePDomainMembers]
 return fastparse.Map(fastparse.Def("domainDecl",func()fastparse.P[parts]{
    member:=fastparse.Alt(
        fastparse.Map(b.DomainFunctionDecl(),func(f func(*PAnnotationsPosition)*PDomainFunction)func(*PAnnotationsPosition)PDomainMember{return func(ap *PAnnotationsPosition)PDomainMember{return f(ap)}}),
        fastparse.Map(b.AxiomDecl(),func(f func(*PAnnotationsPosition)*PAxiom)func(*PAnnotationsPosition)PDomainMember{return func(ap *PAnnotationsPosition)PDomainMember{return f(ap)}}))
    names:=fastparse.Seq2NW(b.Idndef(),fastparse.Map(fastparse.Opt(fpLw(b.TypeList(b.DomainTypeVarDecl()))),sourceParserOption[*sourcePDomainTypeVars]))
    interpretation:=fastparse.Map(fastparse.Opt(fpLw(b.DomainInterps())),sourceParserOption[*PDomainInterpretations])
    return fastparse.Seq2(fastparse.Seq2NW(names,interpretation),b.braces(b.SemiSeparated(b.Annotated(member))))
 }),fpMember(func(ap *PAnnotationsPosition,k *PReserved,t parts)*PDomain{return newSourcePDomain(ap,k,t.F1.F1.F1,t.F1.F1.F2,t.F1.F2,t.F2)}))
}
