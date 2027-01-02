// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
//
// GhostMiscTyping.scala:23–31,99–111,185–220, actual selected
// Parameter/Type zip and strict filter.map for closure specs.
package base

import ast "gobra-direct/ast/frontend"

// Source Vector.drop selected on actual retained Type Vector.
func(v ScopedSourceFrontendTypeVector)ScopedSourceDrop(n int)ScopedSourceFrontendTypeVector{
    if !v.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    lo:=max(n,0)
    if len(v.values)<=lo{return ScopedSourceTypeVector0()}
    if lo==0{return v}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:append([]Type(nil),v.values[lo:]...)}
}
type sourceClosureParamTypePair struct{param ast.PParameter;typ Type}
type sourceClosureParamTypePairsCell struct{_ byte}
type ScopedSourceClosureParamTypePairs struct{
    identity any
    pairs []*sourceClosureParamTypePair
}
func(v ScopedSourceClosureParamTypePairs)check(){
    if len(v.pairs)==0{
        if v.identity!=ast.SourceCanonicalVector0Reference(){panic(sourceFrontendTypeVectorUnavailable{})}
    }else{
        cell,ok:=v.identity.(*sourceClosureParamTypePairsCell)
        if !ok||cell==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    }
}
// Actual f.args zip fType.args, in argument order and shorter size;
// each selected source pair has its own constructor identity.
func ScopedSourceZipClosureParamTypes(params ast.SourceParameterVector,types ScopedSourceFrontendTypeVector)ScopedSourceClosureParamTypePairs{
    if !types.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    n:=min(params.Len(),len(types.values))
    if n==0{return ScopedSourceClosureParamTypePairs{identity:ast.SourceCanonicalVector0Reference()}}
    pairs:=make([]*sourceClosureParamTypePair,n)
    for i:=range pairs{pairs[i]=&sourceClosureParamTypePair{param:params.At(i),typ:types.values[i]}}
    return ScopedSourceClosureParamTypePairs{identity:&sourceClosureParamTypePairsCell{},pairs:pairs}
}
func(v ScopedSourceClosureParamTypePairs)ScopedSourceSize()int{v.check();return len(v.pairs)}
func(v ScopedSourceClosureParamTypePairs)ScopedSourceAt(i int)(ast.PParameter,Type){
    v.check()
    pair:=v.pairs[i]
    if pair==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    return pair.param,pair.typ
}
func(v ScopedSourceClosureParamTypePairs)ScopedSourceFilterThenMapTypes(keep func(ast.PParameter)bool)ScopedSourceFrontendTypeVector{
    v.check()
    if keep==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    retained:=make([]*sourceClosureParamTypePair,0,len(v.pairs))
    for _,pair:=range v.pairs{
        if pair==nil{panic(sourceFrontendTypeVectorUnavailable{})}
        if keep(pair.param){retained=append(retained,pair)}
    }
    // All filter callbacks precede the independent actual map(_._2).
    if len(retained)==0{return ScopedSourceTypeVector0()}
    mapped:=make([]Type,len(retained))
    for i,pair:=range retained{mapped[i]=pair.typ}
    result:=ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:mapped}
    if !result.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    return result
}
