// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Implements.scala18–27,49–105; AdvancedMemberSet.scala75–77.
// Selected actual source PropertyResult and retained counterReasons
// with original strict callback Vec, immutable Iterable/List builder,
// then Vector.from. Ordinary native projection remains unchanged.
package implementation

import (
    "fmt"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/sourcebase"
)

func(i *scopedImplements)SourceResultIn(s *sourcebase.AttributeScope,l,r st.Type)property.ScopedSourcePropertyResult{
    itf,ok:=i.underlying(s,r).(*st.InterfaceT)
    if !ok{return property.ScopedSourceErrorPropEmpty()}
    valid:=i.sourceSyntaxIn(s,l,r)
    if valid.Holds()&&l!=st.NilType&&!itf.IsEmpty(){i.demand(s,l,itf)}
    return valid
}
func(i *scopedImplements)sourceSyntaxIn(s *sourcebase.AttributeScope,l,r st.Type)property.ScopedSourcePropertyResult{
    if _,ok:=i.underlying(s,r).(*st.InterfaceT);!ok{
        return property.ScopedSourceFailedProp(func()string{return r.String()+" is not an interface"},true)
    }
    if l==st.NilType{return property.ScopedSourceSuccessProp()}
    supported:=property.ScopedSourceFailedProp(func()string{return "The type "+l.String()+" is not supported for interface"},!i.identityPreserving(s,l,nil))
    // Original and's RHS is strict, even when supportedSort is failed.
    required:=i.memberSet(s,r)
    provided:=i.memberSet(s,l)
    reasons:=property.NewScopedSourceReasonListBuilder()
    callback:=func(name string,req st.TypeMember)property.ScopedSourceReasonVector{
        if _,pred:=req.(*st.MPredicateSpec);pred{return property.ScopedSourceNoReasons()}
        o,known:=provided.PrepareLookupSource(name)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"implements provided lookup"})}
        if o.IsEmpty(){return property.ScopedSourceOneReason(fmt.Sprintf("%s has no member with name %s",l,name))}
        got:=o.Get()
        if !i.identical(s,i.member(s,req),i.member(s,got)){
            return property.ScopedSourceOneReason("The member "+name+" has a different signature for implementation and interface")
        }
        if got.Ghost()!=req.Ghost(){
            return property.ScopedSourceOneReason("For member "+name+", the 'ghost' declaration for implementation and interface does not match")
        }
        if gm,gmok:=got.(st.Method);gmok{
            if rm,rmok:=req.(st.Method);rmok&&gm.IsPure()!=rm.IsPure(){
                return property.ScopedSourceOneReason("For member "+name+", the 'pure' annotation for implementation and interface does not match")
            }
        }
        if gm,gmok:=got.(st.Method);gmok{
            if rm,rmok:=req.(st.Method);rmok&&rm.IsAtomic()&&!gm.IsAtomic(){
                return property.ScopedSourceOneReason("The implementation of atomic method "+name+" is not marked as atomic")
            }
        }
        return property.ScopedSourceNoReasons()
    }
    completed,known:=required.PrepareEachSourceMemberPathPair(func(name string,p *resolution.SourceMemberPathPair)bool{
        req,ok:=p.Member().(st.TypeMember)
        if !ok{panic(scopedReceiverCollectionUnavailable{stage:"implements source member pair"})}
        reasons.AddAll(callback(name,req))
        return true
    })
    if !known||!completed{panic(scopedReceiverCollectionUnavailable{stage:"implements required traversal"})}
    counterReasons:=reasons.ResultToVector()
    return supported.And(property.ScopedSourceFailedPropFromReasons(counterReasons))
}
