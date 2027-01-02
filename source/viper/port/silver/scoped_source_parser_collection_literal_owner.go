// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1246–1292/1358–1371 actual selected non-map
// collection literal source dynamic args and independent eager fields.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceParserCollectionLiteralOwner struct{
    self PCollectionLiteral
    kind string
    empty bool
    group *PGrouped[*PDelimited[PExp,*PReserved]]
    annotation sourceoption.Option[*PGrouped[PType]]
    extraNative rt.Set[*PDomainType]
    extraVar *PDomainType
    element PType
}
func sourceParserCollectionLiteralArgs(o *sourceParserCollectionLiteralOwner)(sourcewriterlist.List[PExp],bool){
    if o==nil||!sourcePNodeOwned(o.group){return sourcewriterlist.List[PExp]{},false}
    return sourcePDelimitedToSeq(o.group.Inner())
}
func sourceParserBindEmptyLiteral(x PCollectionLiteral,m *POpAppMixin,k *PReserved,kind string,g *PGrouped[*PDelimited[PExp,*PReserved]],ann sourceoption.Option[*PGrouped[PType]])bool{
    if !sourcePNodeOwned(x)||m.sourceOp!=nil||!ann.Known()||!sourcePNodeOwned(g){return false}
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    // Original val extraLocalTypeVariables = pElementType match.
    // Actual fresh default if None, not reused by later def demands.
    t,known:=sourceParserEmptyLiteralElement(ann);if !known{return false}
    var extra scalachamp.Set[*PDomainType]
    var raw rt.Set[*PDomainType]
    var retained *PDomainType
    if d,ok:=t.(*PDomainType);ok&&d.IsTypeVar(){
        retained=d
        extra,raw,known=sourceParserAccessExtra(d)
    }else{extra,known=sourceParserOpEmptyExtra();raw=rt.EmptySet[*PDomainType]()}
    if !known{return false}
    owner:=&sourceParserCollectionLiteralOwner{self:x,kind:kind,empty:true,group:g,annotation:ann,extraNative:raw,extraVar:retained}
    m.sourceOp=&sourceParserOpOwner{self:x,mixin:m,op:k,kind:20,extra:extra,deque:deque,native:m.typeSubstitutions_,collectionLiteral:owner}
    return true
}
func sourceParserBindExplicitLiteral(x PCollectionLiteral,m *POpAppMixin,k *PReserved,kind string,g *PGrouped[*PDelimited[PExp,*PReserved]])bool{
    if !sourcePNodeOwned(x)||m.sourceOp!=nil||!sourcePNodeOwned(g){return false}
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    owner:=&sourceParserCollectionLiteralOwner{self:x,kind:kind,group:g}
    // Original eager signatures receiver args.size first, then
    // independent actual args.head.typ as eager pElementType.
    args,known:=sourceParserCollectionLiteralArgs(owner);if !known{return false}
    sig,known:=sourceParserExplicitLiteralSignatures(kind,args);if !known{return false}
    repeated,known:=sourceParserCollectionLiteralArgs(owner);if !known||repeated.IsEmpty(){return false}
    owner.element=sourcewriterlist.Head(repeated).Typ()
    if !sourcePNodeOwned(owner.element){return false}
    m.sourceOp=&sourceParserOpOwner{self:x,mixin:m,op:k,kind:21,signatures:sig,deque:deque,native:m.typeSubstitutions_,collectionLiteral:owner}
    return true
}
func sourceNewPEmptySeq(k *PReserved,ann sourceoption.Option[*PGrouped[PType]],g *PGrouped[*PDelimited[PExp,*PReserved]],pos Pos)*PEmptySeq{
    x:=&PEmptySeq{op:k,pAnnotatedType:sourcePDelimitedProjection(ann),callArgs:g}
    x.InitPExp(x,pos);x.InitPOpApp()
    if !sourceParserBindEmptyLiteral(x,&x.POpAppMixin,k,"Seq",g,ann){panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Seq owner"})}
    x.extraLocalTypeVariables=x.sourceOp.collectionLiteral.extraNative
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Seq validation"})}
    return x
}
func sourceNewPExplicitSeq(k *PReserved,g *PGrouped[*PDelimited[PExp,*PReserved]],pos Pos)*PExplicitSeq{
    x:=&PExplicitSeq{op:k,callArgs:g}
    x.InitPExp(x,pos);x.InitPOpApp()
    if !sourceParserBindExplicitLiteral(x,&x.POpAppMixin,k,"Seq",g){panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Seq owner"})}
    x.signatures=x.sourceOp.signatures.Values()
    x.pElementType=x.sourceOp.collectionLiteral.element
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Seq validation"})}
    return x
}
func sourceNewPEmptySet(k *PReserved,ann sourceoption.Option[*PGrouped[PType]],g *PGrouped[*PDelimited[PExp,*PReserved]],pos Pos)*PEmptySet{
    x:=&PEmptySet{op:k,pAnnotatedType:sourcePDelimitedProjection(ann),callArgs:g}
    x.InitPExp(x,pos);x.InitPOpApp()
    if !sourceParserBindEmptyLiteral(x,&x.POpAppMixin,k,"Set",g,ann){panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Set owner"})}
    x.extraLocalTypeVariables=x.sourceOp.collectionLiteral.extraNative
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Set validation"})}
    return x
}
func sourceNewPExplicitSet(k *PReserved,g *PGrouped[*PDelimited[PExp,*PReserved]],pos Pos)*PExplicitSet{
    x:=&PExplicitSet{op:k,callArgs:g}
    x.InitPExp(x,pos);x.InitPOpApp()
    if !sourceParserBindExplicitLiteral(x,&x.POpAppMixin,k,"Set",g){panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Set owner"})}
    x.signatures=x.sourceOp.signatures.Values()
    x.pElementType=x.sourceOp.collectionLiteral.element
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Set validation"})}
    return x
}
func sourceNewPEmptyMultiset(k *PReserved,ann sourceoption.Option[*PGrouped[PType]],g *PGrouped[*PDelimited[PExp,*PReserved]],pos Pos)*PEmptyMultiset{
    x:=&PEmptyMultiset{op:k,pAnnotatedType:sourcePDelimitedProjection(ann),callArgs:g}
    x.InitPExp(x,pos);x.InitPOpApp()
    if !sourceParserBindEmptyLiteral(x,&x.POpAppMixin,k,"Multiset",g,ann){panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Multiset owner"})}
    x.extraLocalTypeVariables=x.sourceOp.collectionLiteral.extraNative
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Multiset validation"})}
    return x
}
func sourceNewPExplicitMultiset(k *PReserved,g *PGrouped[*PDelimited[PExp,*PReserved]],pos Pos)*PExplicitMultiset{
    x:=&PExplicitMultiset{op:k,callArgs:g}
    x.InitPExp(x,pos);x.InitPOpApp()
    if !sourceParserBindExplicitLiteral(x,&x.POpAppMixin,k,"Multiset",g){panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Multiset owner"})}
    x.signatures=x.sourceOp.signatures.Values()
    x.pElementType=x.sourceOp.collectionLiteral.element
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Multiset validation"})}
    return x
}
func sourceParserCollectionLiteralFields(x POpApp,o *sourceParserOpOwner)bool{
    a:=o.collectionLiteral
    if a==nil||a.self!=x||!sourcePNodeOwned(o.op)||!sourcePNodeOwned(a.group)||o.args.Known(){return false}
    fields,known:=sourcePDelimitedFields(a.group.Inner());if !known{return false}
    var rawAnn rt.Option[*PGrouped[PType]]
    var rawExtra rt.Set[*PDomainType]
    var rawSig []PTypeSubstitution
    var element PType
    var g *PGrouped[*PDelimited[PExp,*PReserved]]
    var expected PReservedString
    var kind string
    empty:=false
    switch v:=x.(type){
    case *PEmptySeq:empty=true;kind="Seq";expected=SeqObj;g=v.callArgs;rawAnn=v.pAnnotatedType;rawExtra=v.extraLocalTypeVariables
    case *PExplicitSeq:kind="Seq";expected=SeqObj;g=v.callArgs;rawSig=v.signatures;element=v.pElementType
    case *PEmptySet:empty=true;kind="Set";expected=SetObj;g=v.callArgs;rawAnn=v.pAnnotatedType;rawExtra=v.extraLocalTypeVariables
    case *PExplicitSet:kind="Set";expected=SetObj;g=v.callArgs;rawSig=v.signatures;element=v.pElementType
    case *PEmptyMultiset:empty=true;kind="Multiset";expected=MultisetObj;g=v.callArgs;rawAnn=v.pAnnotatedType;rawExtra=v.extraLocalTypeVariables
    case *PExplicitMultiset:kind="Multiset";expected=MultisetObj;g=v.callArgs;rawSig=v.signatures;element=v.pElementType
    default:return false
    }
    if a.group!=g||a.kind!=kind||a.empty!=empty||o.op.Rs()!=expected{return false}
    if empty{
        if !fields.first.IsEmpty()||!fields.inner.IsEmpty()||o.signatures.Known()||!o.extra.Valid()||a.extraNative!=rawExtra||!sourcePDelimitedOptionMatches(rawAnn,a.annotation){return false}
        if a.extraVar==nil{return o.extra.Len()==0&&rawExtra.IsEmpty()}
        if _,known:=sourceParserNullaryDomain(a.extraVar);!known||!a.extraVar.IsTypeVar()||o.extra.Len()!=1||rawExtra.Len()!=1{return false}
        return o.extra.Each(func(v *PDomainType)bool{return v==a.extraVar})
    }
    return fields.first.IsDefined()&&!a.annotation.Known()&&a.element==element&&sourcePNodeOwned(element)&&!o.extra.Valid()&&o.signatures.Known()&&sourceProgramListMatches(o.signatures,rawSig)
}
