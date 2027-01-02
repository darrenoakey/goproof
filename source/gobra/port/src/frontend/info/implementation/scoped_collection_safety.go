// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ExprTyping.scala:374-481,592-615,712-735; ConstantEvaluation.scala:200-211.
package implementation

import (
    "fmt"
    "math/big"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

func newScopedStringConstant() *sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[util.GoString]] {
    a:=&sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[util.GoString]]{Name:"stringConstantEval",Node:nodeReceiver[ast.PExpression]}
    a.Compute=func(s *sourcebase.AttributeScope,n ast.PExpression) ast.SourceAstOption[util.GoString] {
        switch x:=n.(type) {
        case *ast.PStringLit:
            lit:=x.Lit
            if _,known:=util.SourceGoStringSame(lit,lit);!known{panic(scopedReceiverCollectionUnavailable{stage:"actual string constant literal"})}
            return ast.NewSourceAstSome(lit)
        case *ast.PAdd:
            left,right:=x.Left,x.Right
            l:=a.ApplyIn(s,left)
            if !l.IsEmpty(){
                lhs:=l.Get()
                r:=a.ApplyIn(s,right)
                if !r.IsEmpty(){return ast.NewSourceAstSome(lhs.Concat(r.Get()))}
            }
        }
        return ast.NewSourceAstNone[util.GoString]()
    }
    return a
}
func (t *scopedExprSafety) stringIn(s *sourcebase.AttributeScope,n ast.PExpression) (util.GoString,bool) {
    r:=t.strings.ApplyIn(s,n)
    if r.IsEmpty(){return util.GoString{},false}
    return r.Get(),true
}

func (t *scopedExprSafety) typeAssertionIn(s *sourcebase.AttributeScope,n *ast.PTypeAssertion) []sourcebase.Message {
    o:=t.owner
    out:=scopedAppendMessages(o.typeSafety.isExpr.OutIn(s,n.Base),o.typeSafety.isType.OutIn(s,n.Typ))
    bt:=o.ExprTypeIn(s,n.Base)
    u:=o.underlying.UnderlyingTypeIn(s,bt)
    if iface,ok:=u.(*st.InterfaceT); ok {
        typ:=o.SymbTypeIn(s,n.Typ)
        checked:=o.implements.SourceResultIn(s,typ,iface)
        label,failed:=checked.ScopedSourceReasonText(func()string{return fmt.Sprintf("type error: type %v does not implement the interface %v",typ,bt)})
        return scopedAppendMessages(out,sourceGhostError(n.Typ,label,failed).values())
    }
    return scopedAppendMessages(out,sourceGhostError(n.Base,fmt.Sprintf("type error: got %v expected interface",u),true).values())
}
func (t *scopedExprSafety) indexIn(s *sourcebase.AttributeScope,n *ast.PIndexedExp,mayInit bool) []sourcebase.Message {
    o:=t.owner
    base,index:=o.ExprTypeIn(s,n.Base),o.ExprTypeIn(s,n.Index)
    ub,ui:=o.underlying.UnderlyingTypeIn(s,base),o.underlying.UnderlyingTypeIn(s,index)
    // Original nested tuple pattern Single(left) then Single(right).
    b,bok:=st.Single.Unapply(ub)
    if !bok{return sourceGhostError(n.Index,fmt.Sprintf("%v index is not a proper index of %v",ui,ub),true).values()}
    i,iok:=st.Single.Unapply(ui)
    if !iok{return sourceGhostError(n.Index,fmt.Sprintf("%v index is not a proper index of %v",ui,ub),true).values()}
    isInt:=func()bool{_,ok:=i.(*st.IntT);return ok}
    arrayIndex:=func(length *big.Int)[]sourcebase.Message{
        // The source's constant Option.forall is true for None.
        idx:=o.constants.intConstantEvaluationSourceIn(s,n.Index)
        label:=fmt.Sprintf("index %v is out of bounds",n.Index)
        invalid:=false
        if !idx.IsEmpty(){v:=idx.Get();invalid=v.Sign()<0||v.Cmp(length)>=0}
        return sourceGhostError(n.Index,label,invalid).values()
    }
    mapIndex:=func(key st.Type)[]sourcebase.Message{
        // Source constructs the original typed error first even on
        // success, then only a nonempty result enters underlying retry.
        first:=sourceGhostError(n.Index,fmt.Sprintf("%v is not assignable to map key of %v",index,key),!o.assignability.sourceAssignableIn(s,index,key,mayInit))
        if first.len()!=0{return sourceGhostError(n.Index,fmt.Sprintf("%v is not assignable to map key of %v",i,key),!o.assignability.sourceAssignableIn(s,i,key,mayInit)).values()}
        return first.values()
    }
    switch x:=b.(type){
    case *st.ArrayT:
        length:=x.Length()
        if isInt(){return arrayIndex(length)}
    case st.PointerT:
        if array,ok:=x.Elem().(*st.ArrayT);ok{
            length:=array.Length()
            if isInt(){return arrayIndex(length)}
        }
    case *st.SequenceT,*st.SliceT,*st.GhostSliceT,*st.VariadicT:
        if isInt(){return sourceGhostEmptyMessages().values()}
    default:
        if b==st.StringT&&isInt(){
            sOpt:=t.strings.ApplyIn(s,n.Base)
            if !sOpt.IsEmpty(){
                str:=sOpt.Get()
                idxOpt:=o.constants.intConstantEvaluationSourceIn(s,n.Index)
                if !idxOpt.IsEmpty(){
                    idx:=idxOpt.Get()
                    if idx.Sign()<0||str.Length().Cmp(idx)<=0{
                        return sourceGhostError(n,fmt.Sprintf("%v is not a valid index of string viper.gobra.util.GoString@%x.",idx,uint32(str.HashCode())),true).values()
                    }
                }
            }
            return sourceGhostEmptyMessages().values()
        }
        switch m:=b.(type){
        case *st.MapT:return mapIndex(m.Key())
        case *st.MathMapT:return mapIndex(m.Key())
        }
    }
    return sourceGhostError(n.Index,fmt.Sprintf("%v index is not a proper index of %v",i,b),true).values()
}

func (t *scopedExprSafety) sliceIn(s *sourcebase.AttributeScope,n *ast.PSliceExp) []sourcebase.Message {
    o:=t.owner
    b:=o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,n.Base))
    optional:=func(e ast.SourceAstOption[ast.PExpression])ast.SourceAstOption[st.Type]{
        if e.IsEmpty(){return ast.NewSourceAstNone[st.Type]()}
        return ast.NewSourceAstSome(o.ExprTypeIn(s,e.Get()))
    }
    low,high,cap:=optional(n.Low),optional(n.High),optional(n.Cap)
    intOrNone:=func(v ast.SourceAstOption[st.Type])bool{if v.IsEmpty(){return true};_,ok:=v.Get().(*st.IntT);return ok}
    allBounds:=func()bool{return intOrNone(low)&&intOrNone(high)&&intOrNone(cap)}
    switch ty:=b.(type){
    case *st.ArrayT:
        length:=ty.Length()
        if allBounds(){
            return exprMessages(t.sliceBoundsIn(s,n,ast.NewSourceAstSome(length)),sourceGhostError(n.Base,fmt.Sprintf("array %v is not addressable",n.Base),!o.addressability.AddressableIn(s,n.Base)).values())
        }
    case *st.SequenceT:
        // Original Option.fold only creates/type-renders each diagnostic
        // when the actual bound type is Some, then capacity separately.
        errorBound:=func(subject ast.SourceAstOption[ast.PExpression],bound ast.SourceAstOption[st.Type])[]sourcebase.Message{
            if bound.IsEmpty(){return sourceGhostEmptyMessages().values()}
            value:=bound.Get()
            label:=fmt.Sprintf("expected an integer but found %v",value)
            _,ok:=value.(*st.IntT)
            return sourceGhostError(subject,label,!ok).values()
        }
        return exprMessages(errorBound(n.Low,low),errorBound(n.High,high),sourceGhostError(n.Cap,"sequence slice expressions do not allow specifying a capacity",!cap.IsEmpty()).values())
    case *st.ActualPointerT:
        if array,ok:=ty.Elem().(*st.ArrayT);ok{
            length:=array.Length()
            if allBounds(){return t.sliceBoundsIn(s,n,ast.NewSourceAstSome(length))}
        }
    case *st.SliceT,*st.GhostSliceT:
        if allBounds(){return t.sliceBoundsIn(s,n,ast.NewSourceAstNone[*big.Int]())}
    default:
        if b==st.StringT&&intOrNone(low)&&intOrNone(high)&&cap.IsEmpty(){
            length:=ast.NewSourceAstNone[*big.Int]()
            if str,ok:=t.stringIn(s,n.Base);ok{length=ast.NewSourceAstSome(str.Length())}
            return t.sliceBoundsIn(s,n,length)
        }
    }
    show:=func(v ast.SourceAstOption[st.Type])string{
        if v.IsEmpty(){return "None"};return fmt.Sprintf("Some(%v)",v.Get())
    }
    return sourceGhostError(n,fmt.Sprintf("invalid slice with base %v and indexes %s, %s, and %s",b,show(low),show(high),show(cap)),true).values()
}

func (t *scopedExprSafety) sliceBoundsIn(s *sourcebase.AttributeScope,n *ast.PSliceExp,length ast.SourceAstOption[*big.Int])[]sourcebase.Message{
    constant:=func(arg ast.SourceAstOption[ast.PExpression])ast.SourceAstOption[*big.Int]{
        if arg.IsEmpty(){return ast.NewSourceAstNone[*big.Int]()}
        return t.owner.constants.intConstantEvaluationSourceIn(s,arg.Get())
    }
    // Original low.fold by-name default, high.fold retains actual length,
    // and cap.flatMap; all completed before any error callbacks.
    var low,high ast.SourceAstOption[*big.Int]
    if n.Low.IsEmpty(){low=ast.NewSourceAstSome(big.NewInt(0))}else{low=constant(n.Low)}
    if n.High.IsEmpty(){high=length}else{high=constant(n.High)}
    cap:=constant(n.Cap)
    within:=func(x *big.Int)bool{return x.Sign()>=0&&(length.IsEmpty()||x.Cmp(length.Get())<=0)}
    outside:=func(v ast.SourceAstOption[*big.Int])bool{return !v.IsEmpty()&&!within(v.Get())}
    type pair struct{left,right *big.Int}
    zip:=func(l,r ast.SourceAstOption[*big.Int])ast.SourceAstOption[*pair]{
        if l.IsEmpty()||r.IsEmpty(){return ast.NewSourceAstNone[*pair]()}
        return ast.NewSourceAstSome(&pair{l.Get(),r.Get()})
    }
    badOrder:=func(l,r ast.SourceAstOption[*big.Int])bool{
        both:=zip(l,r)
        if both.IsEmpty(){return false}
        p:=both.Get()
        return within(p.left)&&within(p.right)&&p.left.Cmp(p.right)>0
    }
    return exprMessages(
        sourceGhostError(n.Low,fmt.Sprintf("index %s is out of bounds",sourceExprOption(n.Low)),outside(low)).values(),
        sourceGhostError(n.High,fmt.Sprintf("index %s is out of bounds",sourceExprOption(n.High)),outside(high)).values(),
        sourceGhostError(n.Cap,fmt.Sprintf("index %s is out of bounds",sourceExprOption(n.Cap)),outside(cap)).values(),
        sourceGhostError(n,"invalid slice indices: low > high",badOrder(low,high)).values(),
        sourceGhostError(n,"invalid slice indices: high > cap",badOrder(high,cap)).values())
}

func (t *scopedExprSafety) lengthSafetyIn(s *sourcebase.AttributeScope,n ast.PExpression) []sourcebase.Message {
    o:=t.owner
    ty:=o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,n))
    switch ty.(type) {
    case *st.ArrayT,*st.SliceT,*st.GhostSliceT,*st.VariadicT,*st.MapT,*st.MathMapT:
        return sourcebase.NoMessages()
    case *st.SequenceT,*st.SetT,*st.MultisetT,*st.AdtT:
        return o.IsPureExprIn(s,n)
    }
    if ty==st.StringT || exprIsActualArrayPtr(ty) { return sourcebase.NoMessages() }
    return sourceGhostError(n,fmt.Sprintf("expected an array, string, sequence or slice type, but got %v",ty),true).values()
}

func (t *scopedExprSafety) capacitySafetyIn(s *sourcebase.AttributeScope,n ast.PExpression) []sourcebase.Message {
    o:=t.owner
    ty:=o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,n))
    switch ty.(type) {
    case *st.ArrayT,*st.SliceT,*st.GhostSliceT:
        return sourcebase.NoMessages()
    }
    if exprIsActualArrayPtr(ty) { return sourcebase.NoMessages() }
    return sourceGhostError(n,fmt.Sprintf("expected an array or slice type, but got %v",ty),true).values()
}
