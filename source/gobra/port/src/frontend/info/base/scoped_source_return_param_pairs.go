// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// StmtTyping.scala358–372: actual retained ordered tuple Vector and
// separate map(_._1) / map(_._2) selected at its source callers.
package base

import ast "gobra-direct/ast/frontend"

type sourceReturnParamTypePair struct{typ Type;param ast.PParameter}
type sourceReturnParamPairsCell struct{_ byte}
type ScopedSourceReturnParamPairs struct{
    identity any
    pairs []*sourceReturnParamTypePair
}
func ScopedSourceZipReturnParams(types ScopedSourceFrontendTypeVector,params ast.SourceParameterVector)ScopedSourceReturnParamPairs{
    if !types.known(){panic(sourceFrontendTypeVectorUnavailable{})}
    n:=min(len(types.values),params.Len())
    if n==0{return ScopedSourceReturnParamPairs{identity:ast.SourceCanonicalVector0Reference()}}
    pairs:=make([]*sourceReturnParamTypePair,n)
    for i:=range pairs{pairs[i]=&sourceReturnParamTypePair{typ:types.values[i],param:params.At(i)}}
    return ScopedSourceReturnParamPairs{identity:&sourceReturnParamPairsCell{},pairs:pairs}
}
func(v ScopedSourceReturnParamPairs)check(){
    if len(v.pairs)==0{
        if v.identity!=ast.SourceCanonicalVector0Reference(){panic(sourceFrontendTypeVectorUnavailable{})}
    }else{
        cell,ok:=v.identity.(*sourceReturnParamPairsCell)
        if !ok||cell==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    }
}
func(v ScopedSourceReturnParamPairs)ScopedSourceTypes()ScopedSourceFrontendTypeVector{
    v.check()
    if len(v.pairs)==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,len(v.pairs))
    for i,p:=range v.pairs{values[i]=p.typ}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}
func(v ScopedSourceReturnParamPairs)ScopedSourceParams()ast.SourceParameterVector{
    v.check()
    values:=make([]ast.PParameter,len(v.pairs))
    for i,p:=range v.pairs{values[i]=p.param}
    return ast.NewSourceResultOutsVectorFromMapped(values)
}


// Original ExprTyping.getTypeFromCtxt uses returns.size then returns(index)._1,
// not a third map(_._1) Vector.
func(v ScopedSourceReturnParamPairs)ScopedSourcePairSize()int{v.check();return len(v.pairs)}
func(v ScopedSourceReturnParamPairs)ScopedSourcePairTypeAt(i int)Type{v.check();return v.pairs[i].typ}
