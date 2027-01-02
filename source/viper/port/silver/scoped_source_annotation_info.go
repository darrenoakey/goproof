// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver Ast.scala380–383,426–429, and Gobra VprInfo.backendAnnotationToInfo.
// Actual selected singleton source Map1+retained frontend value Vector.
// Downstream ordinary rt.Map/product projection is explicitly unavailable.
package silver

import (
    "reflect"
    "gobra-direct/viper/rt"
    "unicode/utf8"
)

type SourceAnnotationInfoUnavailable struct{Stage string}
func(e SourceAnnotationInfoUnavailable)Error()string{return e.Stage}

type SourceAnnotationValuesVector interface{
    Len() int
    Values() []string
    SourceBackendAnnotationValueAt(int)(string,bool)
    IsSourceBackendAnnotationValuesVector()
    SourceBackendAnnotationValuesBound() bool
}

type sourceAnnotationMap1 struct{
    key string
    vector SourceAnnotationValuesVector
    nilValues *sourceCommentList // actual canonical immutable Nil (empty varargs)
}

// Exact named concrete value class admission before invoking interface
// methods. Silver cannot import the frontend (dependency cycle).
func sourceAnnotationVectorConcrete(v SourceAnnotationValuesVector)bool{
    t:=reflect.TypeOf(v)
    return t!=nil&&t.Kind()==reflect.Struct&&
        t.PkgPath()=="gobra-direct/ast/frontend"&&
        t.Name()=="SourceBackendAnnotationValuesVector"
}

// Map(a.key -> a.values) is actual immutable Map1 allocation, no hash,
// key equality or vector element evaluation. This private carrier holds
// the original key text projection and the exact retained vector value.
// No general source Map or Vector API/identity claim.
func NewScopedSourceAnnotationInfoMap1(key string,values SourceAnnotationValuesVector)(*AnnotationInfo,bool){
    if !utf8.ValidString(key)||!sourceAnnotationVectorConcrete(values)||!values.SourceBackendAnnotationValuesBound(){return nil,false}
    info:=&AnnotationInfo{sourceMap:&sourceAnnotationMap1{key:key,vector:values}}
    info.sourceOwner=info
    return info,true
}

// Actual Scala compiler UnCurry emptyVarargs uses gen.mkNil. Only
// these exact key-only VprInfo calls produce this metadata source site;
// no Vector or ArraySeq witness is fabricated.
func NewScopedSourceAnnotationInfoEmptyVarargs(key string)(*AnnotationInfo,bool){
    if key!="opaque"&&key!="reveal"{return nil,false}
    info:=&AnnotationInfo{sourceMap:&sourceAnnotationMap1{key:key,nilValues:sourceCommentNil}}
    info.sourceOwner=info
    return info,true
}
func(x *AnnotationInfo)sourceMap1Entry()(string,SourceAnnotationValuesVector,*sourceCommentList,bool){
    if x==nil||x.sourceOwner!=x||x.sourceMap==nil{return "",nil,nil,false}
    m:=x.sourceMap
    if m.nilValues!=nil{
        if m.nilValues!=sourceCommentNil||!sourceCommentListValid(m.nilValues)||m.vector!=nil||(m.key!="opaque"&&m.key!="reveal"){return "",nil,nil,false}
        return m.key,nil,m.nilValues,true
    }
    if !sourceAnnotationVectorConcrete(m.vector)||!m.vector.SourceBackendAnnotationValuesBound(){return "",nil,nil,false}
    return m.key,m.vector,nil,true
}
// Prior typed Vector projection remains exact: Nil is not a Vector.
// Other selected Map consumers use the actual closed entry law.
func(x *AnnotationInfo) ScopedSourceMap1()(string,SourceAnnotationValuesVector,bool){
    k,v,n,known:=x.sourceMap1Entry()
    if !known||n!=nil{return "",nil,false}
    return k,v,true
}

// Exact bounded source tail classes. The reporting type has original
// Source.Info comment and isCached laws; its concrete identity is checked
// before method calls, not arbitrary Info or typed nil. Only empty
// projected comments are admitted to the source List.concat result.
func sourceAnnotationTailAdmitted(tail Info)bool{
    switch x:=tail.(type){
    case *NoInfoT:return x==NoInfo
    case *AutoTriggeredT:return x==AutoTriggered
    case *ConsInfo:return x!=nil&&x.sourceAnnotationChainOwner==x&&sourceCommentListValid(x.sourceAnnotationComment)
    case *IdInfo:return x!=nil&&x.sourceOwner==x&&int64(x.id)>=-2147483648&&int64(x.id)<=2147483647
    case *SourcePNodeInfo:return sourceParsedPNodeInfoKnown(x)
    case *StringDependencyAnalysisSourceInfo:return scopedSourceAssumeFalseHeadBound(x)||ScopedSourceSiliconStringDependencyInfoKnown(x)
    case *ExpDependencyAnalysisSourceInfo:return scopedSourceQuantifiedDependencyInfoBound(x)||sourceSiliconExpDependencyKnown(x)
    case *DependencyTypeInfo:return scopedSourceAssumeFalseTailBound(x)
    }
    v:=reflect.ValueOf(tail)
    if !v.IsValid()||v.Kind()!=reflect.Pointer||v.IsNil(){return false}
    t:=v.Type().Elem()
    return t.PkgPath()=="gobra-direct/reporting"&&t.Name()=="SourceVerifierInfo"
}

func NewScopedSourceAnnotationConsInfo(head *AnnotationInfo,tail Info)(*ConsInfo,bool){
    if _,_,_,known:=head.sourceMap1Entry();!known||!sourceAnnotationTailAdmitted(tail){return nil,false}
    return sourceAnnotationConsPairAdmitted(head,tail)
}

// Scala immutable.Map.Map1.contains (2.13.18 line264) compares the
// query String with the retained key, not the value or vector, and
// does not hash. The admitted valid UTF-8 projections preserve JVM
// String UTF-16 equality; no String reference identity is inferred.
func (x *AnnotationInfo) ScopedSourceMap1Contains(key string)(bool,bool){
    k,_,_,known:=x.sourceMap1Entry()
    if !known||!utf8.ValidString(key){return false,false}
    return key==k,true
}

// The existing consumers only demand contains after getUniqueInfo
// succeeds. Keep their ordinary map path unchanged; a retained source
// carrier must never project to an ordinary map or turn unknown into false.
func AnnotationInfo_Contains(x *AnnotationInfo,key string)bool{
    if x!=nil&&(x.sourceMap!=nil||x.sourceOwner!=nil){
        result,known:=x.ScopedSourceMap1Contains(key)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source AnnotationInfo Map1.contains"})}
        return result
    }
    return x.Values().Contains(key)
}

// A retained source carrier remains source-selected even if a copied
// owner is invalid. This is a representation guard, not source Map
// membership or an admission of ordinary maps.
func(x *AnnotationInfo) HasScopedSourceMap1()bool{
    return x!=nil&&(x.sourceMap!=nil||x.sourceOwner!=nil)
}

// Map1.apply (Scala immutable.Map.scala263) compares the query key
// before returning exactly the retained original Vector (no copy).
// Unknown is a technical refusal; known absence uses the source error.
func(x *AnnotationInfo) ScopedSourceMap1Apply(key string)SourceAnnotationValuesVector{
    k,v,n,known:=x.sourceMap1Entry()
    if !known||!utf8.ValidString(key){panic(SourceAnnotationInfoUnavailable{Stage:"source AnnotationInfo Map1.apply"})}
    if key!=k{panic(rt.NewNoSuchElementException("key not found: "+key))}
    // Prior API specifically returns a source Vector. Actual opaque
    // and reveal consumers use contains, not this value projection.
    // Never turn a genuine source Nil into an empty Vector.
    if n!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source AnnotationInfo Map1.apply Nil outside Vector value projection"})}
    return v
}

// Selected retained annotation-root representation, including copied
// owners so an invalid owner cannot fall back to ordinary metadata.
func HasScopedSourceAnnotationRoot(info Info)bool{
    switch x:=info.(type){
    case *AnnotationInfo:return x.HasScopedSourceMap1()
    case *ConsInfo:return x!=nil&&x.sourceAnnotationChainOwner!=nil
    default:return false
    }
}

// Admit only the concrete already-qualified source annotation metadata
// classes; NoInfo must be the canonical singleton and ordinary ConsInfo
// or AnnotationInfo never stand in for source-owned products.
func sourceAnnotationInfoAdmitted(info Info)bool{
    switch x:=info.(type){
    case *AnnotationInfo:
        _,_,_,known:=x.sourceMap1Entry()
        return known
    default:
        return sourceAnnotationTailAdmitted(info)
    }
}

// Exact selected ConsInfo constructor with two original Info fields.
// No general comment sequence, arbitrary Info or metadata equality.
func sourceAnnotationConsPair(head,tail Info)(*ConsInfo,bool){
    if !sourceAnnotationInfoAdmitted(head)||!sourceAnnotationInfoAdmitted(tail){return nil,false}
    return sourceAnnotationConsPairAdmitted(head,tail)
}

func sourceAnnotationConsPairAdmitted(head,tail Info)(*ConsInfo,bool){
    // Demand original source left then right comment, then concatenate.
    // Only the admitted List/Nil slice may reach the cache calculation.
    left,lknown:=sourceAnnotationCommentListOf(head)
    if !lknown{return nil,false}
    right,rknown:=sourceAnnotationCommentListOf(tail)
    var comments *sourceCommentList
    if rknown{
        comments,rknown=sourceCommentListConcat(left,right)
        if !rknown{return nil,false}
    }else{
        // A concrete reporting source comment can be empty Vector,
        // not Nil. For Nil ++ that empty suffix the List factory's
        // result is Nil regardless of suffix identity. Never claim a
        // nonempty left List is retained by this other overload.
        if left!=sourceCommentNil||!sourceAnnotationReportingEmptyComment(tail){return nil,false}
        comments=sourceCommentNil
    }
    cached:=head.IsCached()||tail.IsCached()
    info:=&ConsInfo{head:head,tail:tail,comment:nil,isCached:cached,sourceAnnotationComment:comments}
    info.sourceAnnotationChainOwner=info
    return info,true
}

// MakeInfoPair stable pattern NoInfo: the actual source singleton
// class has no other admitted instances. Different known classes
// cannot match; no structural comparator or native fallback is used.
func sourceAnnotationNoInfo(info Info)(bool,bool){
    if !sourceAnnotationInfoAdmitted(info){return false,false}
    x,isNoInfo:=info.(*NoInfoT)
    return isNoInfo&&x==NoInfo,true
}
func sourceAnnotationMakePair(head,tail Info)Info{
    isNoInfo,known:=sourceAnnotationNoInfo(head)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source MakeInfoPair head stable pattern"})}
    if isNoInfo{
        if !sourceAnnotationInfoAdmitted(tail){panic(SourceAnnotationInfoUnavailable{Stage:"source MakeInfoPair retained tail"})}
        return tail
    }
    isNoInfo,known=sourceAnnotationNoInfo(tail)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source MakeInfoPair tail stable pattern"})}
    if isNoInfo{return head}
    pair,known:=sourceAnnotationConsPair(head,tail)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source MakeInfoPair ConsInfo"})}
    return pair
}

// Source removeUniqueInfo matches ConsInfo before the requested class,
// visits head then tail, and only then calls MakeInfoPair. Retain each
// original leaf; no arbitrary ProductElements or copied owner.
func sourceAnnotationRemoveUniqueInfo[T Info](info Info)Info{
    if !sourceAnnotationInfoAdmitted(info){panic(SourceAnnotationInfoUnavailable{Stage:"source removeUniqueInfo owner"})}
    switch x:=info.(type){
    case *ConsInfo:
        head:=sourceAnnotationRemoveUniqueInfo[T](x.head)
        tail:=sourceAnnotationRemoveUniqueInfo[T](x.tail)
        return sourceAnnotationMakePair(head,tail)
    default:
        if _,ok:=info.(T);ok{return NoInfo}
        return info
    }
}
