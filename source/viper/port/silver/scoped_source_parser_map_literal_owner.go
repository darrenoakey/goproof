// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1376–1410 actual empty Map eager Nil+extra, explicit
// Map dynamic args, independent source signature and component getters.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceParserMapLiteralOwner struct{
    self PMapLiteral
    group *PGrouped[*PDelimited[*PMaplet,*PReserved]]
    annotation sourceParserMapAnnotation
    nativeExtra rt.Set[*PDomainType]
}
func sourceNewPEmptyMap(k *PReserved,ann sourceParserMapAnnotation,g *PGrouped[*PDelimited[*PMaplet,*PReserved]],pos Pos)*PEmptyMap{
    x:=&PEmptyMap{op:k,pAnnotatedType:sourcePDelimitedProjection(ann),callArgs:g}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    // Original actual eager args = Seq() before extra collect.
    args:=sourcewriterlist.Nil[PExp]()
    extra,known:=sourceParserEmptyMapExtra(ann);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Map extra"})}
    raw:=rt.EmptySet[*PDomainType]()
    extra.Each(func(t *PDomainType)bool{raw=raw.Plus(t);return true})
    x.extraLocalTypeVariables=raw
    owner:=&sourceParserMapLiteralOwner{self:x,group:g,annotation:ann,nativeExtra:raw}
    x.sourceOp=&sourceParserOpOwner{self:x,mixin:&x.POpAppMixin,op:k,kind:22,args:args,extra:extra,deque:deque,native:x.typeSubstitutions_,mapLiteral:owner}
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Map owner"})}
    return x
}
func sourceNewPExplicitMap(k *PReserved,g *PGrouped[*PDelimited[*PMaplet,*PReserved]],pos Pos)*PExplicitMap{
    x:=&PExplicitMap{op:k,callArgs:g}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    // All original explicit Map args/signatures/key/value are defs.
    owner:=&sourceParserMapLiteralOwner{self:x,group:g}
    x.sourceOp=&sourceParserOpOwner{self:x,mixin:&x.POpAppMixin,op:k,kind:23,deque:deque,native:x.typeSubstitutions_,mapLiteral:owner}
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Map owner"})}
    return x
}
func sourceParserExplicitMapArgs(owner *sourceParserMapLiteralOwner)(sourcewriterlist.List[PExp],bool){
    var no sourcewriterlist.List[PExp]
    if owner==nil||!sourcePNodeOwned(owner.group){return no,false}
    args,known:=sourcePDelimitedToSeq(owner.group.Inner());if !known{return no,false}
    // Actual Scala source covariance, same List cell, no mapped list.
    return sourcewriterlist.CovariantView[*PMaplet,PExp](args)
}
func sourceParserMapLiteralFields(x POpApp,o *sourceParserOpOwner)bool{
    a:=o.mapLiteral
    if a==nil||a.self!=x||!sourcePNodeOwned(o.op)||o.op.Rs()!=MapObj||!sourcePNodeOwned(a.group)||o.signatures.Known(){return false}
    fields,known:=sourcePDelimitedFields(a.group.Inner());if !known{return false}
    switch v:=x.(type){
    case *PEmptyMap:
        if a.group!=v.callArgs||!sourcePDelimitedOptionMatches(v.pAnnotatedType,a.annotation)||!fields.first.IsEmpty()||!fields.inner.IsEmpty()||!o.args.Known()||!o.args.IsEmpty()||!o.extra.Valid()||a.nativeExtra!=v.extraLocalTypeVariables||o.extra.Len()!=a.nativeExtra.Len(){return false}
        return o.extra.Each(func(t *PDomainType)bool{if _,known:=sourceParserNullaryDomain(t);!known{return false};return t.IsTypeVar()})
    case *PExplicitMap:
        return a.group==v.callArgs&&fields.first.IsDefined()&&!a.annotation.Known()&&!o.args.Known()&&!o.extra.Valid()
    default:return false
    }
}
