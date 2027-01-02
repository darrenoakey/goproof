// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1414–1442 actual Maplet dynamic args/signatures and
// MapDomain/MapRange eager deque/vars/args/extra/signature order.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceNewPMaplet(key PExp,a *PReserved,value PExp,pos Pos)*PMaplet{
    x:=&PMaplet{key:key,a:a,value:value}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    // Original args and signatures are defs, no eager source list.
    owner:=&sourceParserAccessOwner{self:x,tokens:[3]*PReserved{a,nil,nil},mapletKey:key,mapletValue:value}
    x.sourceOp=&sourceParserOpOwner{self:x,mixin:&x.POpAppMixin,op:a,kind:16,deque:deque,native:x.typeSubstitutions_,access:owner}
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Maplet owner"})}
    return x
}
func sourceParserMapletFields(x *PMaplet,o *sourceParserOpOwner)bool{
    a:=o.access
    return a!=nil&&a.self==x&&a.tokens==[3]*PReserved{x.a,nil,nil}&&sourcePNodeOwned(x.a)&&x.a.Rs()==Assign&&sourcePNodeOwned(x.key)&&sourcePNodeOwned(x.value)&&a.mapletKey==x.key&&a.mapletValue==x.value&&!o.args.Known()&&!o.signatures.Known()&&!o.extra.Valid()&&x.signatures==nil
}
func sourceNewPMapDomain(k *PReserved,base *PGrouped[PExp],pos Pos)*PMapDomain{
    x:=&PMapDomain{keyword:k,base:base}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    x.keyType=sourceParserTypeVar("#K");x.valueType=sourceParserTypeVar("#E")
    if !sourcePNodeOwned(base){panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapDomain base"})}
    args:=sourcewriterlist.Literal(base.Inner())
    extra,raw,known:=sourceParserAccessExtra(x.keyType,x.valueType);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapDomain extra"})}
    sig,known:=sourceParserMapExtentSignatures(x.keyType,x.valueType,true);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapDomain signatures"})}
    x.signatures=sig.Values()
    owner:=&sourceParserAccessOwner{tokens:[3]*PReserved{k,nil,nil},key:x.keyType,element:x.valueType,nativeExtra:raw,group:base}
    if !sourceParserAccessAttach(x,&x.POpAppMixin,k,17,deque,args,owner,extra,sig){panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapDomain owner"})}
    return x
}
func sourceNewPMapRange(k *PReserved,base *PGrouped[PExp],pos Pos)*PMapRange{
    x:=&PMapRange{keyword:k,base:base}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    x.keyType=sourceParserTypeVar("#K");x.valueType=sourceParserTypeVar("#E")
    if !sourcePNodeOwned(base){panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapRange base"})}
    args:=sourcewriterlist.Literal(base.Inner())
    extra,raw,known:=sourceParserAccessExtra(x.keyType,x.valueType);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapRange extra"})}
    sig,known:=sourceParserMapExtentSignatures(x.keyType,x.valueType,false);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapRange signatures"})}
    x.signatures=sig.Values()
    owner:=&sourceParserAccessOwner{tokens:[3]*PReserved{k,nil,nil},key:x.keyType,element:x.valueType,nativeExtra:raw,group:base}
    if !sourceParserAccessAttach(x,&x.POpAppMixin,k,18,deque,args,owner,extra,sig){panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapRange owner"})}
    return x
}
