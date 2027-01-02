// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Convertibility.scala actual selected Property with reason.
package implementation
import(
    "fmt"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
)
func(o *scopedLocalTypingOwner)sourceConvertibleResultIn(s *sourcebase.AttributeScope,l,r st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    result:=o.sourceConvertibleCheckIn(s,l,r,mayInit)
    return result.AsResult(func()string{return fmt.Sprintf("property error: %v is not convertible to %v",l,r)})
}
func(o *scopedLocalTypingOwner)sourceConvertibleCheckIn(s *sourcebase.AttributeScope,source,target st.Type,mayInit bool)property.ScopedSourcePropertyResult{
    l,lok:=st.Single.Unapply(source)
    if !lok{return property.ScopedSourceErrorPropEmpty()}
    r,rok:=st.Single.Unapply(target)
    if !rok{return property.ScopedSourceErrorPropEmpty()}
    if o.assignability.sourceAssignableIn(s,l,r,mayInit){return property.ScopedSourceSuccessProp()}
    if mayInit&&o.assignability.sourceAssignableIn(s,l,r,false){
        return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("Type %v may not be converted to type %v in code that may run during the initialization of this current package.",r,l)},true)
    }
    // Original ordered simple extractor cases.
    if _,integer:=l.(*st.IntT);integer&&r==st.Float32T{return property.ScopedSourceSuccessProp()}
    if _,integer:=l.(*st.IntT);integer&&r==st.Float64T{return property.ScopedSourceSuccessProp()}
    if _,floating:=l.(st.FloatT);floating{
        if _,integer:=r.(*st.IntT);integer{return property.ScopedSourceSuccessProp()}
    }
    if _,integer:=l.(*st.IntT);integer{
        if _,other:=r.(*st.IntT);other{return property.ScopedSourceSuccessProp()}
    }
    if slice,ok:=l.(*st.SliceT);ok&&scopedHasIntegerKind(slice.Elem(),o.assignability.bounds.Byte)&&r==st.StringT{
        return property.ScopedSourceSuccessProp()
    }
    if l==st.StringT{
        if slice,ok:=r.(*st.SliceT);ok&&scopedHasIntegerKind(slice.Elem(),o.assignability.bounds.Byte){return property.ScopedSourceSuccessProp()}
    }
    if _,integer:=l.(*st.IntT);integer&&r==st.PermissionT{return property.ScopedSourceSuccessProp()}
    ul,ur:=o.underlying.UnderlyingTypeIn(s,l),o.underlying.UnderlyingTypeIn(s,r)
    if o.identity.IdenticalIn(s,ul,ur){return property.ScopedSourceSuccessProp()}
    if _,integer:=ul.(*st.IntT);integer{
        if _,other:=ur.(*st.IntT);other{return property.ScopedSourceSuccessProp()}
    }
    pointerGuard:=func(le,re st.Type)bool{
        // The extractor binds both elements before the actual two
        // underlying queries and original identicalTypes property.
        if !o.identity.IdenticalIn(s,o.underlying.UnderlyingTypeIn(s,le),o.underlying.UnderlyingTypeIn(s,re)){return false}
        _,ld:=l.(*st.DeclaredT)
        if !ld{return true}
        _,rd:=r.(*st.DeclaredT)
        return !rd
    }
    switch x:=ul.(type){
    case *st.ActualPointerT:
        if y,ok:=ur.(*st.ActualPointerT);ok{
            le,re:=x.Elem(),y.Elem()
            if pointerGuard(le,re){return property.ScopedSourceSuccessProp()}
        }
    case *st.GhostPointerT:
        if y,ok:=ur.(*st.GhostPointerT);ok{
            le,re:=x.Elem(),y.Elem()
            if pointerGuard(le,re){return property.ScopedSourceSuccessProp()}
        }
    }
    return property.ScopedSourceErrorPropEmpty()
}
