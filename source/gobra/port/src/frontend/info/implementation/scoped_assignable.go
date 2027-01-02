// Boolean .apply path of Assignability.scala:104-136 and UnderlyingType.scala:160,213
// at baa53cceb32035d0edf36bad9f132a92a16d8d06. MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
package implementation

import (
 "fmt"
 "strings"
 "gobra-direct/frontend/info/implementation/property"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedBinaryTypes func(*sourcebase.AttributeScope,st.Type,st.Type) bool
type scopedAssignability struct {
	local st.ContextualTypeContext
	bounds util.TypeBounds
	underlying sourcebase.ScopedEval[st.Type,st.Type]
	identical scopedBinaryTypes
	implements func(*sourcebase.AttributeScope,st.Type,st.Type) property.PropertyResult
    sourceImplements func(*sourcebase.AttributeScope,st.Type,st.Type) property.ScopedSourcePropertyResult
}

func scopedTypeContext(t st.Type) (st.ContextualTypeContext,bool) {
	for {
		switch x:=t.(type) {
		case st.PointerT: t=x.Elem()
		case st.ContextualType: return x.Context(),true
		default: return nil,false
		}
	}
}
func scopedDefinedType(t st.Type) bool {
	switch t.(type) {
	case *st.IntT,*st.DeclaredT: return true
	}
	return t==st.BooleanT || t==st.StringT
}
func (a *scopedAssignability) PointerLikeIn(s *sourcebase.AttributeScope,t st.Type) bool {
	t=a.underlying(s,t)
	switch t.(type) {
	case st.PointerT,*st.SliceT,*st.GhostSliceT,*st.MapT,*st.ChannelT,*st.FunctionT,*st.InterfaceT: return true
	}
	return t==st.NilType
}
func (a *scopedAssignability) isUntyped(t st.Type) bool {
	i,ok:=t.(*st.IntT)
	return ok && util.EqualIntegerKinds(i.Kind(),a.bounds.UntypedConst)
}

func scopedPropertyReason(r property.PropertyResult,prefix string) property.PropertyResult {
    reasons,bad:=r.Reasons()
    if !bad { return property.SuccessProp() }
    if len(reasons)>0 { prefix+="\n\treason: "+strings.Join(reasons,"\n\treason: ") }
    return property.FailedProp(func() string { return prefix },true)
}
func (a *scopedAssignability) ResultIn(s *sourcebase.AttributeScope,source,target st.Type,mayInit bool) property.PropertyResult {
    r:=a.checkIn(s,source,target,mayInit)
    if r.Holds() { return r }
    return scopedPropertyReason(r,fmt.Sprintf("property error: %v is not assignable to %v",source,target))
}
func (a *scopedAssignability) ApplyIn(s *sourcebase.AttributeScope,source,target st.Type,mayInit bool) bool {
    return a.ResultIn(s,source,target,mayInit).Holds()
}

func (a *scopedAssignability) checkIn(s *sourcebase.AttributeScope, source,target st.Type, mayInit bool) property.PropertyResult {
	l,lok:=st.Single.Unapply(source)
	r,rok:=st.Single.Unapply(target)
	if !lok || !rok { return property.ErrorProp(nil) }
	if mayInit {
		if lctx,ok:=scopedTypeContext(l); ok && lctx==a.local {
			if rctx,ok:=scopedTypeContext(r); ok && rctx!=a.local {
                return property.FailedProp(func() string { return "Assigning values of types defined in the current package to locations of an interface type that is defined in imported packages is disallowed in code that may run during package initialization." },true)
            }
		}
	}
	if a.isUntyped(l) {
		if _,ok:=a.underlying(s,r).(*st.IntT); ok { return property.SuccessProp() }
	}
	if a.isUntyped(r) {
		if _,ok:=a.underlying(s,l).(*st.IntT); ok { return property.SuccessProp() }
	}
	if a.isUntyped(l) {
		if _,ok:=a.underlying(s,r).(st.FloatT); ok { return property.SuccessProp() }
	}
	if l==st.UnboundedFloatT {
		if _,ok:=a.underlying(s,r).(st.FloatT); ok { return property.SuccessProp() }
	}
	if a.identical(s,l,r) { return property.SuccessProp() }
	if !(scopedDefinedType(l) && scopedDefinedType(r)) && a.identical(s,a.underlying(s,l),a.underlying(s,r)) { return property.SuccessProp() }
	if _,ok:=a.underlying(s,r).(*st.InterfaceT); ok { return a.implements(s,l,r) }
	if c,ok:=l.(*st.ChannelT); ok && c.Mod()==st.Bi {
		if rc,ok:=r.(*st.ChannelT); ok && a.identical(s,c.Elem(),rc.Elem()) { return property.SuccessProp() }
	}
	if l==st.NilType && a.PointerLikeIn(s,r) { return property.SuccessProp() }
	if v,ok:=r.(*st.VariadicT); ok {
		if lv,ok:=l.(*st.VariadicT); ok { return a.ResultIn(s,lv.Elem(),v.Elem(),mayInit) }
		return a.ResultIn(s,l,v.Elem(),mayInit)
	}
	if v,ok:=l.(*st.VariadicT); ok {
		if sl,ok:=r.(*st.SliceT); ok && a.identical(s,v.Elem(),sl.Elem()) { return property.SuccessProp() }
	}
	if l==st.BooleanT && r==st.AssertionT { return property.SuccessProp() }
	switch lt:=l.(type) {
	case *st.SequenceT:
		if rt,ok:=r.(*st.SequenceT); ok { return a.ResultIn(s,lt.Elem(),rt.Elem(),mayInit) }
	case *st.SetT:
		if rt,ok:=r.(*st.SetT); ok { return a.ResultIn(s,lt.Elem(),rt.Elem(),mayInit) }
	case *st.MultisetT:
		if rt,ok:=r.(*st.MultisetT); ok { return a.ResultIn(s,lt.Elem(),rt.Elem(),mayInit) }
	case *st.OptionT:
		if rt,ok:=r.(*st.OptionT); ok { return a.ResultIn(s,lt.Elem(),rt.Elem(),mayInit) }
	case *st.IntT:
		if r==st.PermissionT { return property.SuccessProp() }
	}
	return property.ErrorProp(nil)
}
