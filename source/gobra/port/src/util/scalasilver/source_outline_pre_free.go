// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Silver Expressions.scala183–199,256–258, Visitor.scala161–178;
// Gobra OutlinesImpl.scala preFree. Bounded actual LocalVar-only domain.
// Other AbstractLocalVar products, even if subsequently filtered out,
// can affect the source Set shape and cannot be silently discarded.
package scalasilver

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewritervec"
    vpr "gobra-direct/viper/silver"
)

type outlineFreeSet = scalachamp.Set[*vpr.LocalVar]
// Actual shallowCollect result stores each matched PF result separately;
// outer flatten occurs only after all shallow matches have completed.
type outlineFreeMatch struct{
    values []*vpr.LocalVar
    set outlineFreeSet
    isSet bool
}
func(d *SourceOutlineLocalVarCollections)sourceFreeVars(e vpr.Exp,ignore outlineFreeSet,active map[vpr.Node]bool)(outlineFreeSet,bool){
    matches,known:=d.sourceFreeShallow(e,ignore,active)
    if !known{return outlineFreeSet{},false}
    var flattened []*vpr.LocalVar
    for _,m:=range matches{
        if m.isSet{
            if !m.set.Each(func(v *vpr.LocalVar)bool{flattened=append(flattened,v);return true}){return outlineFreeSet{},false}
        }else{flattened=append(flattened,m.values...)}
    }
    return d.ToSet(flattened)
}

// Actual Visitor.shallowCollect PF.lift: defined matches produce one
// result, unmatched node descends in ordered subnodes. Cycle guard is
// active-path only. No generic legacy visitor fallback or Result erasure.
func(d *SourceOutlineLocalVarCollections)sourceFreeShallow(n vpr.Node,ignore outlineFreeSet,active map[vpr.Node]bool)([]outlineFreeMatch,bool){
    if !sourceOutlineNodeAdmitted(n){return nil,false}
    if active[n]{return nil,false}
    active[n]=true
    defer delete(active,n)
    switch x:=n.(type){
    case *vpr.Let:
        binding,exp,body:=x.Variable(),x.Exp(),x.Body()
        left,known:=d.sourceFreeVars(exp,ignore,active)
        if !known{return nil,false}
        if !sourceOutlineNodeAdmitted(binding){return nil,false}
        v:=binding.LocalVar() // actual retained lazy declaration projection
        if !sourceOutlineNodeAdmitted(v)||!SourceLocalVarAdmitted(v){return nil,false}
        ignoring,known:=ignore.Add(v)
        if !known{return nil,false}
        right,known:=d.sourceFreeVars(body,ignoring,active)
        if !known{return nil,false}
        union,_,known:=scalachamp.Concat(left,right)
        if !known{return nil,false}
        return []outlineFreeMatch{{set:union,isSet:true}},true
    case vpr.QuantifiedExp:
        if marked,known:=vpr.ScopedSourceQuantifiedProductStatus(x);marked{
            if !known{return nil,false}
            // Actual q.variables.map(_.localVar) has same eager scope
            // source cell. Retain completed mapped Vector before toSet.
            decls,known:=vpr.ScopedSourceLowerQuantifiedDecls(x);if !known{return nil,false}
            locals,known:=sourcewritervec.Map(decls,func(d vpr.Declaration)(*vpr.LocalVar,bool){
                decl,ok:=d.(*vpr.LocalVarDecl);if !ok||!sourceOutlineNodeAdmitted(decl){return nil,false}
                v:=decl.LocalVar()
                return v,sourceOutlineNodeAdmitted(v)
            });if !known{return nil,false}
            vars,known:=d.ToSet(locals.Values());if !known{return nil,false}
            ignoring,_,known:=scalachamp.Concat(ignore,vars);if !known{return nil,false}
            subs,known:=vpr.ScopedSourceQuantifiedSubExps(x);if !known{return nil,false}
            var values []*vpr.LocalVar
            // Actual q.subExps.flatMap(source free Set) consumes each
            // callback result in order, then publishes fresh result Vec.
            for i:=0;i<subs.Len();i++{
                free,known:=d.sourceFreeVars(subs.At(i),ignoring,active);if !known{return nil,false}
                if !free.Each(func(v *vpr.LocalVar)bool{values=append(values,v);return true}){return nil,false}
            }
            mapped,known:=sourcewritervec.BuildFrom(subs,values);if !known{return nil,false}
            return []outlineFreeMatch{{values:mapped.Values()}},true
        }
        variables:=x.Variables()
        locals:=make([]*vpr.LocalVar,len(variables))
        for i,decl:=range variables{
            if !sourceOutlineNodeAdmitted(decl){return nil,false}
            locals[i]=decl.LocalVar()
            if !sourceOutlineNodeAdmitted(locals[i]){return nil,false}
        }
        vars,known:=d.ToSet(locals)
        if !known{return nil,false}
        ignoring,_,known:=scalachamp.Concat(ignore,vars)
        if !known{return nil,false}
        // Source q.subExps is a retained lazy attribute; it excludes
        // Trigger/LocalVarDecl/Type nodes, not a generic walk of triggers.
        var values []*vpr.LocalVar
        for _,sub:=range x.SubExps(){
            free,known:=d.sourceFreeVars(sub,ignoring,active)
            if !known{return nil,false}
            if !free.Each(func(v *vpr.LocalVar)bool{values=append(values,v);return true}){return nil,false}
        }
        return []outlineFreeMatch{{values:values}},true
    case *vpr.LocalVar:
        // AbstractLocalVar.unapply supplies name even though wildcard
        // ignores it. Compare only with the actual Set; if guard fails,
        // still use the original unmatched subnodes branch below.
        _=x.Name()
        found,known:=ignore.Contains(x)
        if !known{return nil,false}
        if !found{return []outlineFreeMatch{{values:[]*vpr.LocalVar{x}}},true}
    }
    children:=vpr.Nodes.Subnodes(n)
    var out []outlineFreeMatch
    for _,child:=range children{
        matches,known:=d.sourceFreeShallow(child,ignore,active)
        if !known{return nil,false}
        out=append(out,matches...)
    }
    return out,true
}

// Actual source Set.collect{case x:LocalVar=>x}. All represented values
// have the admitted LocalVar class, but the source factory and builder
// are still demanded (HashSet stays HashSet even after collect).
func(d *SourceOutlineLocalVarCollections)sourceCollectLocalVars(free outlineFreeSet)(outlineFreeSet,bool){
    b,known:=scalachamp.NewBuilder(d.ops,free.Factory())
    if !known{return outlineFreeSet{},false}
    if !free.Each(func(v *vpr.LocalVar)bool{return b.Add(v)}){return outlineFreeSet{},false}
    return b.Result(),true
}

// OutlinesImpl preFree: complete map of each actual freeVariables/collect
// before foldLeft of the resulting source Sets in original sequence order.
// No generic union of slices or reordered eager fold.
func(d *SourceOutlineLocalVarCollections)FreeFromExpressions(exprs []vpr.Exp)(outlineFreeSet,bool){
    if d==nil||d.ops==nil{return outlineFreeSet{},false}
    mapped:=make([]outlineFreeSet,len(exprs))
    for i,e:=range exprs{
        ignore,known:=scalachamp.Empty(d.ops,scalachamp.SetFactory)
        if !known{return outlineFreeSet{},false}
        free,known:=d.sourceFreeVars(e,ignore,make(map[vpr.Node]bool))
        if !known{return outlineFreeSet{},false}
        mapped[i],known=d.sourceCollectLocalVars(free)
        if !known{return outlineFreeSet{},false}
    }
    result,known:=scalachamp.Empty(d.ops,scalachamp.SetFactory)
    if !known{return outlineFreeSet{},false}
    for _,free:=range mapped{
        result,_,known=scalachamp.Concat(result,free)
        if !known{return outlineFreeSet{},false}
    }
    return result,true
}

// Actual retained source Vector input; map all free-variable Sets
// before independent foldLeft, never infer source identity from slice.
func(d *SourceOutlineLocalVarCollections)FreeFromExpressionVector(exprs sourcewritervec.SourceWriterEffectVector[vpr.Exp])(outlineFreeSet,bool){
    if d==nil||d.ops==nil||!exprs.Known(){return outlineFreeSet{},false}
    mapped,known:=sourcewritervec.Map(exprs,func(e vpr.Exp)(outlineFreeSet,bool){
        ignore,known:=scalachamp.Empty(d.ops,scalachamp.SetFactory);if !known{return outlineFreeSet{},false}
        free,known:=d.sourceFreeVars(e,ignore,make(map[vpr.Node]bool));if !known{return outlineFreeSet{},false}
        return d.sourceCollectLocalVars(free)
    });if !known{return outlineFreeSet{},false}
    result,known:=scalachamp.Empty(d.ops,scalachamp.SetFactory);if !known{return outlineFreeSet{},false}
    for i:=0;i<mapped.Len();i++{
        result,_,known=scalachamp.Concat(result,mapped.At(i));if !known{return outlineFreeSet{},false}
    }
    return result,true
}
