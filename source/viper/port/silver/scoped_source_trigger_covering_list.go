// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// GenericTriggerGenerator.scala buildTriggersCovering. Scala2.13.18
// List.filterCommon492–568 and strict Seq diff/intersect source.
// Selected retained Vector/List continuation only. No active default
// generator dispatch, or result claim for unqualified source inputs.
package silver

import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewritervec"
)

// Actual List.filterCommon callback order, reusing the maximal
// accepted terminal suffix. Before any rejected element, no new
// List occurrence is needed. No callback is repeated on copied values.
func sourceTriggerListFilter[A any](list *scopedSourceTriggerList[A],p func(A)(bool,bool))(*scopedSourceTriggerList[A],bool){
    var accepted []A
    var suffix *scopedSourceTriggerList[A]
    suffixStart:=0
    for n:=list;n!=nil;n=n.tail{
        keep,known:=p(n.head)
        if !known{return nil,false}
        if keep{
            if suffix==nil{suffix=n;suffixStart=len(accepted)}
            accepted=append(accepted,n.head)
        }else{
            suffix=nil
        }
    }
    result:=suffix
    limit:=len(accepted)
    if suffix!=nil{limit=suffixStart}
    for i:=limit-1;i>=0;i--{result=sourceTriggerListCons(accepted[i],result)}
    return result,true
}

// Actual retained original application triple. The collector must
// have produced these two List occurrences at its real source site;
// arbitrary native functionApps projections are not admitted.
type scopedSourceTriggerApplication struct{
    exp Exp
    covered,extra *scopedSourceTriggerList[*LocalVar]
}

// Actual Vector left operand of vars.diff(vs). The original input
// comes from the retained quantifier variable map; recursive needed
// is the resulting original Vector factory, not a List or set.
type scopedSourceTriggerNeededVars struct{
    id *scopedSourceOutlineVectorId
    values []*LocalVar
    lower sourcewritervec.SourceWriterEffectVector[*LocalVar]
    lowerMarked bool
}
func scopedSourceTriggerNeededFromMapped(mapped scopedSourceTriggerMappedVars)(scopedSourceTriggerNeededVars,bool){
    if !mapped.known(){return scopedSourceTriggerNeededVars{},false}
    if mapped.lowerMarked{return scopedSourceTriggerNeededFromLower(mapped.lower)}
    return scopedSourceTriggerNeededVars{id:mapped.id,values:mapped.values},true
}
func(v scopedSourceTriggerNeededVars) diff(right *scopedSourceTriggerList[*LocalVar],law *ScopedSourceTriggerLocalVarSeqLaw)(scopedSourceTriggerNeededVars,bool){
    if law==nil||law.ops==nil||!v.known(){return scopedSourceTriggerNeededVars{},false}
    values,kind,known:=scalachamp.DiffVector(v.values,sourceTriggerListValues(right),law.ops)
    if !known{return scopedSourceTriggerNeededVars{},false}
    switch kind{
    case scalachamp.VectorDiffReuseLeft:return v,true
    case scalachamp.VectorDiffCanonicalEmpty:return v.fresh(nil)
    case scalachamp.VectorDiffFresh:
        if len(values)==0||len(values)>32{return scopedSourceTriggerNeededVars{},false}
        return v.fresh(values)
    default:return scopedSourceTriggerNeededVars{},false
    }
}

// Original buildTriggersCovering source order. Inputs are actual retained
// source Vector and List products. Base-case creates a real TriggerSet
// and fresh source tuple once. First recursive branch is fully evaluated,
// then the exclude branch, then List ++ shares the latter suffix.
// No automatic-trigger dispatch until the actual application collector
// and source membership/traversal owners are qualified.
func scopedSourceBuildTriggersCovering(vars scopedSourceTriggerNeededVars,
    functs scopedSourceTriggerAppSeq,
    currentTrigger *scopedSourceTriggerList[Exp],extra *scopedSourceTriggerList[*LocalVar],
    law *ScopedSourceTriggerLocalVarSeqLaw)(*scopedSourceTriggerList[*scopedSourceTriggerCandidate],bool){
    if law==nil||law.ops==nil||!vars.known(){return nil,false}
    if len(vars.values)==0{
        p:=newScopedSourceTriggerCandidate(currentTrigger,extra)
        if !p.bound(){return nil,false}
        return sourceTriggerListCons[*scopedSourceTriggerCandidate](p,nil),true
    }
    empty,known:=functs.nilPattern()
    if !known{return nil,false}
    if empty{return nil,true}
    next,rest,known:=functs.headTail()
    if !known{return nil,false}
    if _,known:=sourceTriggerExpressionKeyClass(next.exp);!known{return nil,false}
    needed,known:=vars.diff(next.covered,law)
    if !known{return nil,false}
    filtered,known:=rest.filter(func(app scopedSourceTriggerApplication)(bool,bool){
        // Actual List.intersect(needed).nonEmpty is strict; preserve
        // all occurrence-count callbacks, not the ordinary any-match.
        match,known:=scalachamp.IntersectStrictList(sourceTriggerListValues(app.covered),needed.values,law.ops)
        if !known{return false,false}
        return len(match)!=0,true
    })
    if !known{return nil,false}
    extended:=sourceTriggerListAppend(currentTrigger,next.exp)
    extras,known:=sourceTriggerExtraVarsDistinct(extra,next.extra,law)
    if !known{return nil,false}
    included,known:=scopedSourceBuildTriggersCovering(needed,filtered,extended,extras,law)
    if !known{return nil,false}
    excluded,known:=scopedSourceBuildTriggersCovering(vars,rest,currentTrigger,extra,law)
    if !known{return nil,false}
    return sourceTriggerListConcat(included,excluded),true
}

func(v scopedSourceTriggerNeededVars)known()bool{
    if len(v.values)>32{return false}
    if v.lowerMarked{
        if v.id!=nil||!v.lower.Known()||v.lower.Len()!=len(v.values){return false}
        for i,x:=range v.values{if v.lower.At(i)!=x{return false}}
    }else if v.id==nil||(len(v.values)==0)!=(v.id==scopedSourceOutlineVector0){return false}
    for _,x:=range v.values{if x==nil||x.Self()!=x{return false}}
    return true
}
func scopedSourceTriggerNeededFromLower(lower sourcewritervec.SourceWriterEffectVector[*LocalVar])(scopedSourceTriggerNeededVars,bool){
    if !lower.Known(){return scopedSourceTriggerNeededVars{},false}
    result:=scopedSourceTriggerNeededVars{lower:lower,lowerMarked:true,values:lower.Values()}
    return result,result.known()
}
func(v scopedSourceTriggerNeededVars)fresh(values []*LocalVar)(scopedSourceTriggerNeededVars,bool){
    if !v.known()||len(values)>32{return scopedSourceTriggerNeededVars{},false}
    if v.lowerMarked{
        lower,known:=sourcewritervec.BuildFrom(v.lower,values)
        if !known{return scopedSourceTriggerNeededVars{},false}
        return scopedSourceTriggerNeededFromLower(lower)
    }
    result:=scopedSourceTriggerNeededVars{id:scopedSourceOutlineMappedId(len(values)),values:values}
    return result,result.known()
}
