// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostExprTyping.scala:120-260 (type witnesses, comparability, option/collection primitives).
package implementation

import (
    "gobra-direct/frontend/info/implementation/property"
    "fmt"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

func (o *scopedLocalTypingOwner) ghostComparableErrorsIn(s *sourcebase.AttributeScope,l,r st.Type,n ast.PNode) []sourcebase.Message {
    // Actual tuple-pattern Single(left), Single(right): a failed
    // left extractor bypasses the right extractor. failedProp label
    // is by-name and is only demanded for failing original property.
    valid:=false
    if ls,lok:=st.Single.Unapply(l);lok{
        if rs,rok:=st.Single.Unapply(r);rok{
            valid=o.assignability.SourceAssignableResultIn(s,ls,rs,false).Holds()||o.assignability.SourceAssignableResultIn(s,rs,ls,false).Holds()
        }
    }
    result:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: %v is not comparable in ghost with %v",l,r)},!valid)
    return sourceAssignmentPropertyMessages(n,result).values()
}

func (t *scopedExprSafety) ghostCollectionIn(s *sourcebase.AttributeScope,n ast.PExpression) ([]sourcebase.Message,bool) {
    o:=t.owner
    no:=sourcebase.NoMessages()
    typ:=func(x ast.PExpression) st.Type { return o.ExprTypeIn(s,x) }
    under:=func(x st.Type) st.Type { return o.underlying.UnderlyingTypeIn(s,x) }
    isExpr:=func(x ast.PExpression) []sourcebase.Message { return o.typeSafety.isExpr.OutIn(s,x) }
    both:=func(x,y ast.PExpression) []sourcebase.Message { return scopedAppendMessages(isExpr(x),isExpr(y)) }
    switch x:=n.(type) {
    case *ast.PTypeOf:
        out:=isExpr(x.Exp)
        if len(out)!=0 { return out,true }
        actual:=under(typ(x.Exp))
        label:=fmt.Sprintf("typeOf expects an argument of an interface type, but got %v instead.",x.Exp)
        _,iface:=actual.(*st.InterfaceT)
        return sourceGhostError(x.Exp,label,!iface).values(),true
    case *ast.PTypeExpr:
        return o.typeSafety.isType.OutIn(s,x.Typ),true
    case *ast.PIsComparable:
        ty:=o.ambiguity.ExprOrTypeTypeIn(s,x.Exp)
        _,iface:=under(ty).(*st.InterfaceT)
        actual:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not an interface type",ty)},!iface)
        if actual.Holds(){return sourceGhostEmptyMessages().values(),true}
        if ty==st.SortT{return sourceGhostEmptyMessages().values(),true}
        return sourceGhostError(x,fmt.Sprintf("expected interface or type, but got an expression of type %v",ty),true).values(),true
    case *ast.PGhostEquals:
        return o.ghostComparableErrorsIn(s,typ(x.Left),typ(x.Right),x),true
    case *ast.PGhostUnequals:
        return o.ghostComparableErrorsIn(s,typ(x.Left),typ(x.Right),x),true
    case *ast.POptionNone:
        return o.typeSafety.isType.OutIn(s,x.T),true
    case *ast.POptionSome:
        return isExpr(x.Exp),true
    case *ast.POptionGet:
        out:=isExpr(x.Exp)
        ty:=typ(x.Exp)
        _,option:=ty.(*st.OptionT)
        return scopedAppendMessages(out,sourceGhostError(x.Exp,fmt.Sprintf("expected an option type, but got %v",ty),!option).values()),true
    case *ast.PElem:
        out:=both(x.Left,x.Right)
        switch r:=under(typ(x.Right)).(type) {
        case st.GhostCollectionType:
            return scopedAppendMessages(out,o.ghostComparableErrorsIn(s,typ(x.Left),r.Elem(),x)),true
        case *st.MapT:
            return scopedAppendMessages(out,o.ghostComparableErrorsIn(s,typ(x.Left),r.Key(),x)),true
        case *st.AdtT:
            return out,true
        default:
            return scopedAppendMessages(out,sourceGhostError(x.Right,fmt.Sprintf("expected a ghost collection, but got %v",r),true).values()),true
        }
    case *ast.PMultiplicity:
        out:=both(x.Left,x.Right)
        l,r:=typ(x.Left),under(typ(x.Right))
        if c,ok:=r.(st.GhostCollectionType); ok {
            elem:=c.Elem()
            return scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,o.sourceComparableTypesResultIn(s,l,elem)).values()),true
        }
        return scopedAppendMessages(out,sourceGhostError(x.Right,fmt.Sprintf("expected a ghost collection, but got %v",r),true).values()),true
    case *ast.PRangeSequence:
        out:=both(x.Low,x.High)
        l,r:=typ(x.Low),typ(x.High)
        lowLabel:=fmt.Sprintf("expected an integer, but got %v",l)
        _,li:=l.(*st.IntT)
        out=scopedAppendMessages(out,sourceGhostError(x.Low,lowLabel,!li).values())
        highLabel:=fmt.Sprintf("expected an integer, but got %v",r)
        _,ri:=r.(*st.IntT)
        return scopedAppendMessages(out,sourceGhostError(x.High,highLabel,!ri).values()),true
    case *ast.PSequenceAppend:
        out:=both(x.Left,x.Right)
        l,r:=typ(x.Left),typ(x.Right)
        ul,ur:=under(l),under(r)
        leftLabel:=fmt.Sprintf("expected a sequence, but got %v",l)
        _,ls:=ul.(*st.SequenceT)
        out=scopedAppendMessages(out,sourceGhostError(x.Left,leftLabel,!ls).values())
        rightLabel:=fmt.Sprintf("expected a sequence, but got %v",r)
        _,rs:=ur.(*st.SequenceT)
        out=scopedAppendMessages(out,sourceGhostError(x.Right,rightLabel,!rs).values())
        // Original mergeableTypes.errors: typeMerge first; its
        // failedProp diagnostic message is by-name.
        return scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,o.identity.sourceMergeableResultIn(s,l,r)).values()),true
    case *ast.PSequenceConversion:
        ty:=typ(x.Exp)
        switch ty.(type) { case *st.SequenceT,*st.ArrayT,*st.SliceT,*st.GhostSliceT,*st.VariadicT,*st.OptionT: return isExpr(x.Exp),true }
        return sourceGhostError(x.Exp,fmt.Sprintf("expected an array, slice, sequence, or option type, but got %v",ty),true).values(),true
    case *ast.PSetConversion:
        ty:=under(typ(x.Exp))
        switch ty.(type) { case *st.SequenceT,*st.SetT,*st.OptionT: return isExpr(x.Exp),true }
        return sourceGhostError(x.Exp,fmt.Sprintf("expected a sequence, set or option type, but got %v",ty),true).values(),true
    case *ast.PMultisetConversion:
        ty:=under(typ(x.Exp))
        switch ty.(type) { case *st.SequenceT,*st.MultisetT,*st.OptionT: return isExpr(x.Exp),true }
        return sourceGhostError(x.Exp,fmt.Sprintf("expected a sequence, multiset or option type, but got %v",ty),true).values(),true
    case *ast.PSubset:
        return t.unorderedBinaryIn(s,x,x.Left,x.Right),true
    case *ast.PUnion:
        return t.unorderedBinaryIn(s,x,x.Left,x.Right),true
    case *ast.PIntersection:
        return t.unorderedBinaryIn(s,x,x.Left,x.Right),true
    case *ast.PSetMinus:
        return t.unorderedBinaryIn(s,x,x.Left,x.Right),true
    case *ast.PMapKeys:
        return t.mapProjectionIn(s,x,x.Exp,false),true
    case *ast.PMapValues:
        return t.mapProjectionIn(s,x,x.Exp,false),true
    case *ast.PMathMapConversion:
        return t.mapProjectionIn(s,x,x.Exp,true),true
    case *ast.PFullPerm,*ast.PImplicitFullPerm,*ast.PWildcardPerm,*ast.PNoPerm:
        return no,true
    default:
        return nil,false
    }
}

func (t *scopedExprSafety) mapProjectionIn(s *sourcebase.AttributeScope,n,op ast.PExpression,conversion bool) []sourcebase.Message {
    o:=t.owner
    u:=o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,op))
    single,ok:=st.Single.Unapply(u)
    if ok {
        switch single.(type) {
        case *st.MapT:
            return o.typeSafety.isExpr.OutIn(s,op)
        case *st.MathMapT:
            if !conversion { return o.typeSafety.isExpr.OutIn(s,op) }
        }
    }
    if conversion { return sourceGhostError(n,fmt.Sprintf("expected a map, but got a %v",u),true).values() }
    return sourceGhostError(n,fmt.Sprintf("expected a map, but got %v",u),true).values()
}


func (t *scopedExprSafety) unorderedBinaryIn(s *sourcebase.AttributeScope,n,l,r ast.PExpression) []sourcebase.Message {
    o:=t.owner
    out:=scopedAppendMessages(o.typeSafety.isExpr.OutIn(s,l),o.typeSafety.isExpr.OutIn(s,r))
    lt,rt:=o.ExprTypeIn(s,l),o.ExprTypeIn(s,r)
    ul,ur:=o.underlying.UnderlyingTypeIn(s,lt),o.underlying.UnderlyingTypeIn(s,rt)
    labelLeft:=fmt.Sprintf("expected an unordered collection, but got %v",lt)
    _,lu:=ul.(st.GhostUnorderedCollectionType)
    out=scopedAppendMessages(out,sourceGhostError(l,labelLeft,!lu).values())
    labelRight:=fmt.Sprintf("expected an unordered collection, but got %v",rt)
    _,ru:=ur.(st.GhostUnorderedCollectionType)
    out=scopedAppendMessages(out,sourceGhostError(r,labelRight,!ru).values())
    return scopedAppendMessages(out,sourceAssignmentPropertyMessages(n,o.identity.sourceMergeableResultIn(s,lt,rt)).values())
}
