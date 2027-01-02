// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Actual bounded root Sanitizer.scala fresh and calculateContext prefix
// through remainingReplacements -- bounds and exact keySet assertion.
// Actual rewrite strategy remains unqualified.
package scalasilver

import (
    "strconv"
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)

// Actual fresh(name,scope) lookup loop, including initial -1, signed
// Scala Int addition and decimal rendering. Equal text does not imply
// a JVM String reference; all actual set operations use retained Ops.
func sourceOutlineFreshName(name string,scope scalachamp.Set[string])(string,bool){
    number:=int32(-1)
    freshName:=name
    for{
        found,known:=scope.Contains(freshName)
        if !known{return "",false}
        if !found{return freshName,true}
        number++
        freshName=name+"$"+strconv.FormatInt(int64(number),10)
    }
}

type SourceOutlineBinderPrefix struct{
    names *scalachamp.Ops[string]
    bounds scalachamp.Set[string]
    remaining scalachamp.Map[string,*vpr.LocalVar]
    scope scalachamp.Set[string]
    renaming scalachamp.Map[string,string]
}

// Source calculateContext for actual Let/QuantifiedExp at the first
// rewritten root. The source binder.scopedDecls occurrence is retained;
// name collect and set complete before intersection and scope union,
// then fresh names in actual intersection iteration order.
func(c SourceOutlineInstantiationContext)RootBinderPrefix(e vpr.Exp)(SourceOutlineBinderPrefix,bool,bool){
    if c.names==nil||!sourceOutlineNodeAdmitted(e){return SourceOutlineBinderPrefix{},false,false}
    var binder vpr.Scope
    switch x:=e.(type){
    case *vpr.Let:binder=x
    case vpr.QuantifiedExp:binder=x
    default:return SourceOutlineBinderPrefix{},false,true
    }
    var names []string
    var sourceNames sourcewritervec.SourceWriterEffectVector[string]
    sourceMarked:=false
    if q,ok:=e.(vpr.QuantifiedExp);ok{
        marked,known:=vpr.ScopedSourceQuantifiedProductStatus(q)
        if marked{
            if !known{return SourceOutlineBinderPrefix{},true,false}
            decls,known:=vpr.ScopedSourceLowerQuantifiedDecls(q);if !known{return SourceOutlineBinderPrefix{},true,false}
            // Actual scope Vector.collect: every admitted declaration
            // is a LocalVarDecl, complete fresh name Vector before toSet.
            sourceNames,known=sourcewritervec.Map(decls,func(d vpr.Declaration)(string,bool){
                v,ok:=d.(*vpr.LocalVarDecl)
                if !ok||!sourceOutlineNodeAdmitted(v){return "",false}
                name:=v.Name()
                return name,utf8.ValidString(name)
            })
            if !known{return SourceOutlineBinderPrefix{},true,false}
            sourceMarked=true
        }
    }
    if !sourceMarked{
    for _,decl:=range binder.ScopedDecls(){
        // All actual scopedDecls in admitted Let/Quantifier constructors
        // are LocalVarDecl; unknown representation is not an omitted name.
        v,ok:=decl.(*vpr.LocalVarDecl)
        if !ok||!sourceOutlineNodeAdmitted(v){return SourceOutlineBinderPrefix{},true,false}
        name:=v.Name()
        if !utf8.ValidString(name){return SourceOutlineBinderPrefix{},true,false}
        names=append(names,name)
    }
    }else{names=sourceNames.Values()}
    boundBuilder,known:=scalachamp.NewBuilder(c.names,scalachamp.SetFactory)
    if !known||!boundBuilder.AddValues(names){return SourceOutlineBinderPrefix{},true,false}
    bounds:=boundBuilder.Result()
    intersection,known:=c.scope.Intersect(bounds)
    if !known{return SourceOutlineBinderPrefix{},true,false}
    scope,_,known:=scalachamp.Concat(c.scope,bounds)
    if !known{return SourceOutlineBinderPrefix{},true,false}
    renaming:=c.renaming
    if !intersection.Each(func(name string)bool{
        freshName,known:=sourceOutlineFreshName(name,scope)
        if !known{return false}
        renaming,known=renaming.Updated(name,freshName)
        if !known{return false}
        scope,known=scope.Add(freshName)
        return known
    }){return SourceOutlineBinderPrefix{},true,false}
    remaining,known:=c.replacements.RemoveAllCompactKeys(bounds)
    if !known{return SourceOutlineBinderPrefix{},true,false}
    // The actual source Context is still constructed only after its
    // separately bound keys.toSet assertion in CompleteContext.
    return SourceOutlineBinderPrefix{c.names,bounds,remaining,scope,renaming},true,true
}


// Finish the actual calculateContext assertion and then construct its
// Context value. A false known assertion is the source Scala AssertionError,
// not technical unknown. Unknown representation is still a refusal.
func(p SourceOutlineBinderPrefix)CompleteContext()(SourceOutlineInstantiationContext,bool){
    if p.names==nil{return SourceOutlineInstantiationContext{},false}
    empty,known:=scalachamp.SourceMapKeySetIntersectionEmpty(p.remaining,p.renaming)
    if !known{return SourceOutlineInstantiationContext{},false}
    rt.Assert(empty,nil)
    return SourceOutlineInstantiationContext{p.names,p.scope,p.remaining,p.renaming},true
}
