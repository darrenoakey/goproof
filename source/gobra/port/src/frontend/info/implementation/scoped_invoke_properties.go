// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Assignability.scala:51-98 and Convertibility.scala.
package implementation

import (
    "fmt"
    "strings"

    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
)

func (a *scopedAssignability) MultiResultIn(s *sourcebase.AttributeScope,right,left []st.Type,mayInit bool) property.PropertyResult {
    failed:=func(m string) property.PropertyResult { return property.FailedProp(func() string { return m },true) }
    switch property.StrictAssignMode(len(left),len(right)) {
    case property.Single:
        if len(right)==1 {
            if tuple,ok:=right[0].(*st.InternalTupleT); ok {
                if _,variadic:=left[len(left)-1].(*st.VariadicT); variadic {
                    return a.MultiResultIn(s,tuple.Ts(),left,mayInit)
                }
            }
        }
        result:=property.SuccessProp()
        for i,source:=range right { result=result.And(a.ResultIn(s,source,left[i],mayInit)) }
        return result
    case property.Multi:
        t:=right[0]
        if m,ok:=t.(*st.InternalSingleMulti); ok { t=m.Mul() }
        if tuple,ok:=t.(*st.InternalTupleT); ok { return a.MultiResultIn(s,tuple.Ts(),left,mayInit) }
        if _,variadic:=left[len(left)-1].(*st.VariadicT); len(left)==len(right)+1 && variadic {
            return a.MultiResultIn(s,right,left[:len(left)-1],mayInit)
        }
        return failed(fmt.Sprintf("got %v but expected tuple type of size %d",right[0],len(left)))
    case property.Variadic:
        v,ok:=left[len(left)-1].(*st.VariadicT)
        if !ok {
            names:=make([]string,len(left))
            for i,t:=range left { names[i]=t.String() }
            return failed("expected the last element of Vector("+strings.Join(names,", ")+") to be a variadic type")
        }
        result:=property.SuccessProp()
        fixed:=left[:len(left)-1]
        for i:=0;i<max(len(fixed),len(right));i++ {
            source,target:=st.UnknownType,v.Elem()
            if i<len(right) { source=right[i] }
            if i<len(fixed) { target=fixed[i] }
            result=result.And(a.ResultIn(s,source,target,mayInit))
        }
        return result
    default:
        return failed(fmt.Sprintf("cannot assign %d to %d elements",len(right),len(left)))
    }
}

func (o *scopedLocalTypingOwner) convertibleIn(s *sourcebase.AttributeScope,l,r st.Type,mayInit bool) property.PropertyResult {
    result:=o.convertibleCheckIn(s,l,r,mayInit)
    return scopedPropertyReason(result,fmt.Sprintf("property error: %v is not convertible to %v",l,r))
}
func (o *scopedLocalTypingOwner) convertibleCheckIn(s *sourcebase.AttributeScope,source,target st.Type,mayInit bool) property.PropertyResult {
    success:=property.SuccessProp()
    invalid:=property.ErrorProp(nil)
    l,lok:=st.Single.Unapply(source)
    r,rok:=st.Single.Unapply(target)
    if !lok || !rok { return invalid }
    if o.assignability.ApplyIn(s,l,r,mayInit) { return success }
    if mayInit && o.assignability.ApplyIn(s,l,r,false) {
        return property.FailedProp(func() string { return fmt.Sprintf("Type %v may not be converted to type %v in code that may run during the initialization of this current package.",r,l) },true)
    }
    _,li:=l.(*st.IntT)
    _,ri:=r.(*st.IntT)
    _,lf:=l.(st.FloatT)
    if (li && (ri || r==st.Float32T || r==st.Float64T || r==st.PermissionT)) || (lf && ri) { return success }
    bytes:=func(t st.Type) bool {
        sl,ok:=t.(*st.SliceT)
        return ok && scopedHasIntegerKind(sl.Elem(),o.assignability.bounds.Byte)
    }
    if (bytes(l) && r==st.StringT) || (l==st.StringT && bytes(r)) { return success }
    ul,ur:=o.underlying.UnderlyingTypeIn(s,l),o.underlying.UnderlyingTypeIn(s,r)
    if o.identity.IdenticalIn(s,ul,ur) { return success }
    _,li=ul.(*st.IntT)
    _,ri=ur.(*st.IntT)
    if li && ri { return success }
    pointeesIdentical:=func(x,y st.PointerT) bool {
        return o.identity.IdenticalIn(s,o.underlying.UnderlyingTypeIn(s,x.Elem()),o.underlying.UnderlyingTypeIn(s,y.Elem()))
    }
    _,ld:=l.(*st.DeclaredT)
    _,rd:=r.(*st.DeclaredT)
    switch x:=ul.(type) {
    case *st.ActualPointerT:
        if y,ok:=ur.(*st.ActualPointerT); ok && pointeesIdentical(x,y) && !(ld && rd) { return success }
    case *st.GhostPointerT:
        if y,ok:=ur.(*st.GhostPointerT); ok && pointeesIdentical(x,y) && !(ld && rd) { return success }
    }
    return invalid
}
