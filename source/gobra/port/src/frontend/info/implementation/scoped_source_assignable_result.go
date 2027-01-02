// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Assignability.scala24–47,101–139 and BaseProperty.scala94–98.
// Actual selected property source result body. Existing native
// compatibility path is separate; no raw result/reason promotion.
package implementation

import (
    "fmt"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
)

func(a *scopedAssignability)SourceAssignableResultIn(s *sourcebase.AttributeScope,source,target st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    result:=a.sourceAssignableCheckIn(s,source,target,mayInit)
    // Original createFlatPropertyWithReason always calls asResult,
    // including None => fresh successProp. Label remains by-name.
    return result.AsResult(func()string{return fmt.Sprintf("property error: %v is not assignable to %v",source,target)})
}
func(a *scopedAssignability)sourceAssignableIfInit(left,right st.Type)property.ScopedSourcePropertyResult{
    if lctx,ok:=scopedTypeContext(left);ok&&lctx==a.local{
        if rctx,ok:=scopedTypeContext(right);ok&&rctx!=a.local{
            return property.ScopedSourceFailedProp(func()string{return "Assigning values of types defined in the current package to locations of an interface type that is defined in imported packages is disallowed in code that may run during package initialization."},true)
        }
    }
    return property.ScopedSourceSuccessProp()
}
func(a *scopedAssignability)sourceAssignableCheckIn(s *sourcebase.AttributeScope,source,target st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    l,lok:=st.Single.Unapply(source)
    if !lok{return property.ScopedSourceErrorPropEmpty()}
    r,rok:=st.Single.Unapply(target)
    if !rok{return property.ScopedSourceErrorPropEmpty()}
    if mayInit&&!a.sourceAssignableIfInit(l,r).Holds(){
        // Source guard's property apply and later result are two
        // separate actual calls on the same original inputs.
        return a.sourceAssignableIfInit(l,r)
    }
    if a.isUntyped(l){
        if _,ok:=a.underlying(s,r).(*st.IntT);ok{return property.ScopedSourceSuccessProp()}
    }
    if a.isUntyped(r){
        if _,ok:=a.underlying(s,l).(*st.IntT);ok{return property.ScopedSourceSuccessProp()}
    }
    if a.isUntyped(l){
        if _,ok:=a.underlying(s,r).(st.FloatT);ok{return property.ScopedSourceSuccessProp()}
    }
    if l==st.UnboundedFloatT{
        if _,ok:=a.underlying(s,r).(st.FloatT);ok{return property.ScopedSourceSuccessProp()}
    }
    if a.identical(s,l,r){return property.ScopedSourceSuccessProp()}
    if !(scopedDefinedType(l)&&scopedDefinedType(r))&&a.identical(s,a.underlying(s,l),a.underlying(s,r)){
        return property.ScopedSourceSuccessProp()
    }
    if _,ok:=a.underlying(s,r).(*st.InterfaceT);ok{
        if a.sourceImplements==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual source implements property"})}
        return a.sourceImplements(s,l,r)
    }
    if channel,ok:=l.(*st.ChannelT);ok{
        le:=channel.Elem()
        if channel.Mod()==st.Bi{
            if other,ok:=r.(*st.ChannelT);ok{
                re:=other.Elem()
                if a.identical(s,le,re){return property.ScopedSourceSuccessProp()}
            }
        }
    }
    if l==st.NilType&&a.sourcePointerLikeIn(s,r){return property.ScopedSourceSuccessProp()}
    if lv,ok:=l.(*st.VariadicT);ok{
        if rv,ok:=r.(*st.VariadicT);ok{return a.SourceAssignableResultIn(s,lv.Elem(),rv.Elem(),mayInit)}
    }
    if rv,ok:=r.(*st.VariadicT);ok{return a.SourceAssignableResultIn(s,l,rv.Elem(),mayInit)}
    if lv,ok:=l.(*st.VariadicT);ok{
        if slice,ok:=r.(*st.SliceT);ok&&a.identical(s,lv.Elem(),slice.Elem()){return property.ScopedSourceSuccessProp()}
    }
    if l==st.BooleanT&&r==st.AssertionT{return property.ScopedSourceSuccessProp()}
    switch lt:=l.(type){
    case *st.SequenceT:
        if rt,ok:=r.(*st.SequenceT);ok{return a.SourceAssignableResultIn(s,lt.Elem(),rt.Elem(),mayInit)}
    case *st.SetT:
        if rt,ok:=r.(*st.SetT);ok{return a.SourceAssignableResultIn(s,lt.Elem(),rt.Elem(),mayInit)}
    case *st.MultisetT:
        if rt,ok:=r.(*st.MultisetT);ok{return a.SourceAssignableResultIn(s,lt.Elem(),rt.Elem(),mayInit)}
    case *st.OptionT:
        if rt,ok:=r.(*st.OptionT);ok{return a.SourceAssignableResultIn(s,lt.Elem(),rt.Elem(),mayInit)}
    case *st.IntT:
        if r==st.PermissionT{return property.ScopedSourceSuccessProp()}
    }
    return property.ScopedSourceErrorPropEmpty()
}


// The selected source Boolean Property.apply path, retaining the exact
// result and delayed failure labels even when only Holds is consumed.
func(a *scopedAssignability)sourceAssignableIn(s *sourcebase.AttributeScope,source,target st.Type,mayInit bool)bool{
    return a.SourceAssignableResultIn(s,source,target,mayInit).Holds()
}
