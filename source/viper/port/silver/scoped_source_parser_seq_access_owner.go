// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1295–1356 actual selected RangeSeq/Lookup/Update/Size
// distinct eager trait deque, variables, args, extra Set and signatures.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceParserAccessOwner struct{
    self POpApp
    tokens [3]*PReserved
    key,element *PDomainType
    nativeExtra rt.Set[*PDomainType]
    mapletKey,mapletValue PExp
    group *PGrouped[PExp]
}
func sourceParserAccessExtra(vars ...*PDomainType)(scalachamp.Set[*PDomainType],rt.Set[*PDomainType],bool){
    var no scalachamp.Set[*PDomainType]
    raw:=rt.EmptySet[*PDomainType]()
    // Actual source Set varargs List and fresh builder.
    actual:=sourcewriterlist.Literal(vars...)
    builder,known:=scalachamp.NewBuilder(sourceParserOpTypeSetOps,scalachamp.SetFactory);if !known{return no,raw,false}
    if !sourcewriterlist.Forall(actual,func(t *PDomainType)bool{
        if _,known:=sourceParserNullaryDomain(t);!known||!t.IsTypeVar(){return false}
        return builder.Add(t)
    }){return no,raw,false}
    set:=builder.Result()
    // Native projection held, source Set is retained.
    set.Each(func(t *PDomainType)bool{raw=raw.Plus(t);return true})
    return set,raw,true
}
func sourceParserAccessAttach(x POpApp,m *POpAppMixin,k *PReserved,kind int,deque *sourceParserDeque[PTypeSubstitution],args sourcewriterlist.List[PExp],a *sourceParserAccessOwner,extra scalachamp.Set[*PDomainType],sig sourcewriterlist.List[PTypeSubstitution])bool{
    if !sourcePNodeOwned(x)||m==nil||m.sourceOp!=nil||!args.Known()||!sig.Known()||!sourcewriterlist.Forall(args,sourcePNodeOwnedExp){return false}
    a.self=x
    m.sourceOp=&sourceParserOpOwner{self:x,mixin:m,op:k,kind:kind,args:args,signatures:sig,extra:extra,deque:deque,native:m.typeSubstitutions_,access:a}
    _,known:=sourceParserOpFields(x)
    return known
}
func sourcePNodeOwnedExp(x PExp)bool{return sourcePNodeOwned(x)}
func sourceNewPRangeSeq(l *PReserved,low PExp,d *PReserved,high PExp,r *PReserved,pos Pos)*PRangeSeq{
    x:=&PRangeSeq{l:l,low:low,ds:d,high:high,r:r}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    args:=sourcewriterlist.Literal(low,high)
    sig,known:=sourceParserRangeSeqSignatures();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source RangeSeq signatures"})}
    x.signatures=sig.Values()
    a:=&sourceParserAccessOwner{tokens:[3]*PReserved{l,d,r}}
    if !sourceParserAccessAttach(x,&x.POpAppMixin,l,12,deque,args,a,scalachamp.Set[*PDomainType]{},sig){panic(SourceAnnotationInfoUnavailable{Stage:"actual source RangeSeq owner"})}
    return x
}
func sourceNewPLookup(base PExp,l *PReserved,idx PExp,r *PReserved,pos Pos)*PLookup{
    x:=&PLookup{base:base,l:l,idx:idx,r:r}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    x.keyType=POpAppObj.PArg(1)
    args:=sourcewriterlist.Literal(base,idx)
    extra,raw,known:=sourceParserAccessExtra(x.keyType);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Lookup extra"})}
    sig,known:=sourceParserLookupSignatures(x.keyType);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Lookup signatures"})}
    x.signatures=sig.Values()
    a:=&sourceParserAccessOwner{tokens:[3]*PReserved{l,nil,r},key:x.keyType,nativeExtra:raw}
    if !sourceParserAccessAttach(x,&x.POpAppMixin,l,13,deque,args,a,extra,sig){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Lookup owner"})}
    return x
}
func sourceNewPUpdate(base PExp,l *PReserved,key PExp,assign *PReserved,value PExp,r *PReserved,pos Pos)*PUpdate{
    x:=&PUpdate{base:base,l:l,key:key,a:assign,value:value,r:r}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    x.keyType=POpAppObj.PArg(1);x.elementType=POpAppObj.PArg(2)
    args:=sourcewriterlist.Literal(base,key,value)
    extra,raw,known:=sourceParserAccessExtra(x.keyType,x.elementType);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Update extra"})}
    sig,known:=sourceParserUpdateSignatures(x.keyType,x.elementType);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Update signatures"})}
    x.signatures=sig.Values()
    a:=&sourceParserAccessOwner{tokens:[3]*PReserved{l,assign,r},key:x.keyType,element:x.elementType,nativeExtra:raw}
    if !sourceParserAccessAttach(x,&x.POpAppMixin,l,14,deque,args,a,extra,sig){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Update owner"})}
    return x
}
func sourceNewPSize(l *PReserved,seq PExp,r *PReserved,pos Pos)*PSize{
    x:=&PSize{l:l,seq:seq,r:r}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    x.keyType=sourceParserTypeVar("#K");x.elementType=sourceParserTypeVar("#E")
    // Original Size extra before args.
    extra,raw,known:=sourceParserAccessExtra(x.keyType,x.elementType);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Size extra"})}
    args:=sourcewriterlist.Literal(seq)
    sig,known:=sourceParserSizeSignatures(x.keyType,x.elementType);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Size signatures"})}
    x.signatures=sig.Values()
    a:=&sourceParserAccessOwner{tokens:[3]*PReserved{l,nil,r},key:x.keyType,element:x.elementType,nativeExtra:raw}
    if !sourceParserAccessAttach(x,&x.POpAppMixin,l,15,deque,args,a,extra,sig){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Size owner"})}
    return x
}
func sourceParserAccessFields(x POpApp,o *sourceParserOpOwner)bool{
    a:=o.access
    if a==nil||a.self!=x||!o.signatures.Known(){return false}
    var tok [3]*PReserved
    var expected [3]PReservedString
    var key,elem *PDomainType
    var sig []PTypeSubstitution
    switch v:=x.(type){
    case *PRangeSeq:tok=[3]*PReserved{v.l,v.ds,v.r};expected=[3]PReservedString{LBracketObj,DotDot,RParenObj};sig=v.signatures
    case *PLookup:tok=[3]*PReserved{v.l,nil,v.r};expected=[3]PReservedString{LBracketObj,nil,RBracketObj};key=v.keyType;sig=v.signatures
    case *PUpdate:tok=[3]*PReserved{v.l,v.a,v.r};expected=[3]PReservedString{LBracketObj,Assign,RBracketObj};key,elem=v.keyType,v.elementType;sig=v.signatures
    case *PSize:tok=[3]*PReserved{v.l,nil,v.r};expected=[3]PReservedString{OrObj,nil,OrObj};key,elem=v.keyType,v.elementType;sig=v.signatures
    case *PMapDomain:if a.group!=v.base||!sourcePNodeOwned(v.base){return false};tok=[3]*PReserved{v.keyword,nil,nil};expected=[3]PReservedString{PKwOp_DomainObj,nil,nil};key,elem=v.keyType,v.valueType;sig=v.signatures
    case *PMapRange:if a.group!=v.base||!sourcePNodeOwned(v.base){return false};tok=[3]*PReserved{v.keyword,nil,nil};expected=[3]PReservedString{Range,nil,nil};key,elem=v.keyType,v.valueType;sig=v.signatures
    default:return false
    }
    if a.tokens!=tok||a.key!=key||a.element!=elem||!sourceProgramListMatches(o.signatures,sig){return false}
    for i,t:=range tok{if expected[i]==nil{if t!=nil{return false}}else if !sourcePNodeOwned(t)||t.Rs()!=expected[i]{return false}}
    if key==nil{return elem==nil&&!o.extra.Valid()}
    if _,k:=sourceParserNullaryDomain(key);!k||!key.IsTypeVar(){return false}
    n:=1
    if elem!=nil{if _,k:=sourceParserNullaryDomain(elem);!k||!elem.IsTypeVar(){return false};n=2}
    if !o.extra.Valid()||o.extra.Len()!=n||a.nativeExtra.Len()!=n{return false}
    return o.extra.Each(func(v *PDomainType)bool{return v==key||v==elem})
}
