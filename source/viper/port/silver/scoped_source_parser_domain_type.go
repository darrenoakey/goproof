// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// FastParser669 / ParseAst398–404 actual PDomainType primary
// optional type argument group and separate eager typeArgs demands.
package silver
import(
    "gobra-direct/viper/deps/fastparse"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceParsedDomainTypeGroup=PGrouped[*PDelimited[PType,*PReserved]]
type sourceParsedDomainTypeOwner struct{
    self *PDomainType
    domain *PIdnRef
    args sourceoption.Option[*sourceParsedDomainTypeGroup]
    typeArguments,subNodes sourcewriterlist.List[PType]
}
func sourceParsedDomainTypeFields(x *PDomainType)(*sourceParsedDomainTypeOwner,bool){
    if !sourcePNodeOwned(x)||x.sourceParsedDomainType==nil{return nil,false}
    o:=x.sourceParsedDomainType
    if o.self!=x||!sourcePDelimitedRef(o.domain,x.domain)||!sourcePDelimitedOptionMatches(x.args,o.args){return nil,false}
    if !o.args.IsEmpty(){if _,k:=sourcePDelimitedFields(o.args.Get().Inner());!k{return nil,false}}
    return o,true
}
func sourceParsedDomainTypeArgs(x *PDomainType)(sourcewriterlist.List[PType],bool){
    var no sourcewriterlist.List[PType]
    o,k:=sourceParsedDomainTypeFields(x);if !k{return no,false}
    // Original args.map(_.inner.toSeq).getOrElse(Nil),
    // fresh Some around exact same source lazy List only on Some.
    mapped:=sourceoption.None[sourcewriterlist.List[PType]]()
    if !o.args.IsEmpty(){
        v,k:=sourcePDelimitedToSeq(o.args.Get().Inner());if !k{return no,false}
        mapped=sourceoption.Some(v)
    }
    if mapped.IsEmpty(){return sourcewriterlist.Nil[PType](),true}
    return mapped.Get(),true
}
func newSourceParsedDomainType(domain *PIdnRef,args sourceoption.Option[*sourceParsedDomainTypeGroup],pos Pos)*PDomainType{
    // Actual primary fields before constructor body, avoiding the
    // native eager TypeArgs approximation and duplicate lazy demand.
    x:=&PDomainType{domain:domain,args:sourcePDelimitedProjection(args)}
    x.InitPNode(x,pos)
    o:=&sourceParsedDomainTypeOwner{self:x,domain:domain,args:args}
    x.sourceParsedDomainType=o
    x.genericName_=domain.Name()
    values,k:=sourceParsedDomainTypeArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed DomainType arguments"})}
    o.typeArguments=values;x.typeArguments_=values.Values()
    x.kind_=Unresolved
    // Original independent eager subNodes=typeArgs demand.
    values,k=sourceParsedDomainTypeArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed DomainType subNodes"})}
    o.subNodes=values
    return x
}
func sourceParsedDomainTypeEager(x *PDomainType,sub bool)(sourcewriterlist.List[PType],bool){
    var no sourcewriterlist.List[PType]
    o,k:=sourceParsedDomainTypeFields(x)
    if !k||!sourceProgramListMatches(o.typeArguments,x.typeArguments_)||!o.subNodes.Known(){return no,false}
    if sub{return o.subNodes,true}
    return o.typeArguments,true
}
func sourceParserDomainTyp(b *FastParserBase)fastparse.P[*PDomainType]{
    return b.posRule("domainTyp",func()fastparse.P[PosFunc[*PDomainType]]{
        domain:=b.Idnref[PTypeDeclaration]()
        args:=fastparse.Map(fastparse.Opt(fpLw(b.TypeList(b.Typ()))),sourceParserOption[*sourceParsedDomainTypeGroup])
        return fastparse.Map(fastparse.Seq2NW(domain,args),func(t rt.Tuple2[*PIdnRef,sourceoption.Option[*sourceParsedDomainTypeGroup]])PosFunc[*PDomainType]{
            return func(pos Pos)*PDomainType{return newSourceParsedDomainType(t.F1,t.F2,pos)}
        })
    })
}
func sourceParsedDomainTypeChildFields(x *PDomainType,emit func(PNode)bool)bool{
    o,k:=sourceParsedDomainTypeFields(x);if !k{return false}
    return emit(o.domain)&&(o.args.IsEmpty()||emit(o.args.Get()))
}
