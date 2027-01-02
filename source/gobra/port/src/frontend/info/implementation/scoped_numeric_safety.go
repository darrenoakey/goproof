// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ExprTyping.scala:27-35,226,368-373,484-516,550-580,737-750,928-943;
// Assignability.scala:281-297.
package implementation

import (
	"fmt"
	"math/big"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
    "gobra-direct/frontend/info/implementation/property"
	"gobra-direct/util"
    "gobra-direct/viper/rt"
)

func scopedHasIntegerKind(t st.Type,k util.IntegerKind) bool {
	i,ok:=t.(*st.IntT)
	return ok && util.EqualIntegerKinds(i.Kind(),k)
}

func (o *scopedLocalTypingOwner) intWithinBoundsIn(s *sourcebase.AttributeScope,n ast.PExpression,typ st.Type) []sourcebase.Message {
    return o.sourceIntWithinBoundsIn(s,n,typ).values()
}
func (o *scopedLocalTypingOwner) sourceIntWithinBoundsIn(s *sourcebase.AttributeScope,n ast.PExpression,typ st.Type) sourceGhostMessagesVector {
	if scopedHasIntegerKind(typ,o.expressions.bounds.UntypedConst) {
		ctx:=o.expressions.nonInterfaceContextIn(s,n)
        var mapped ast.SourceAstOption[st.Type]
        if ctx.IsEmpty(){mapped=sourceContextNone()}else{mapped=sourceContextSome(o.underlying.UnderlyingTypeIn(s,ctx.Get()))}
        if mapped.IsEmpty(){return sourceGhostEmptyMessages()}
        typ=mapped.Get()
		if _,ok:=typ.(*st.IntT); !ok {
			return sourceGhostError(n,fmt.Sprintf("%v is not assignable to type %v",n,typ),true)
		}
	}
    // The actual flat Property constructor evaluates constVal first;
    // None succeeds without underlyingType or label. Failed label is by-name.
    value:=o.constants.intConstantEvaluationSourceIn(s,n)
    holds:=true
    if !value.IsEmpty(){
        v:=value.Get()
        i,known:=o.underlying.UnderlyingTypeIn(s,typ).(*st.IntT)
        if !known { util.Violation(fmt.Sprintf("Expected an integer type but instead received %v.",typ)) }
        if b,bounded:=i.Kind().(util.BoundedIntegerKind);bounded{
            holds=v.Cmp(b.Lower())>=0 && v.Cmp(b.Upper())<=0
        }
    }
    result:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: constant expression %v overflows %v",n,typ)},!holds)
    return sourceAssignmentPropertyMessages(n,result)
}

func (o *scopedLocalTypingOwner) isUntypedIntegerConstIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
	if !scopedHasIntegerKind(o.ExprTypeIn(s,n),o.expressions.bounds.UntypedConst) { return false }
	return o.constants.intConstantEvaluationSourceIn(s,n).IsDefined()
}

func (t *scopedExprSafety) binaryIn(s *sourcebase.AttributeScope,n ast.PBinaryExp) []sourcebase.Message {
    o:=t.owner
    mayInit:=o.mayInit.MayInitIn(s,n)
    l,r:=o.ambiguity.ExprOrTypeTypeIn(s,n.GetLeft()),o.ambiguity.ExprOrTypeTypeIn(s,n.GetRight())
    assign:=func(from,to st.Type,src ast.PNode)sourceGhostMessagesVector{
        return sourceAssignmentPropertyMessages(src,o.assignability.SourceAssignableResultIn(s,from,to,mayInit))
    }
    switch n.(type){
    case *ast.PEquals,*ast.PUnequals,*ast.PLess,*ast.PAtMost,*ast.PGreater,*ast.PAtLeast,*ast.PAnd,*ast.POr:
        lr,rl:=assign(l,r,n),assign(r,l,n)
        var assignable sourceGhostMessagesVector
        if lr.len()==0||rl.len()==0{assignable=sourceGhostEmptyMessages()}else{
            assignable=sourceGhostError(n,"neither operand is assignable to the type of the other operand",true)
        }
        var applicable sourceGhostMessagesVector
        if assignable.len()==0{
            switch n.(type){
            case *ast.PEquals,*ast.PUnequals:
                applicable=sourceAssignmentPropertyMessages(n,o.sourceComparableTypesResultIn(s,l,r))
            case *ast.PLess,*ast.PAtMost,*ast.PGreater,*ast.PAtLeast:
                applicable=sourceGhostMessageConcat(o.sourceOrderedErrorsIn(s,l,n.GetLeft()),o.sourceOrderedErrorsIn(s,r,n.GetRight()))
            default:
                applicable=sourceGhostMessageConcat(assign(l,st.AssertionT,n.GetLeft()),assign(r,st.AssertionT,n.GetRight()))
            }
        }else{applicable=sourceGhostEmptyMessages()}
        return sourceGhostMessageConcat(assignable,applicable).values()
    case *ast.PShiftLeft,*ast.PShiftRight:
        return t.shiftIn(s,n,l,r,assign).values()
    }
    _,isAdd:=n.(*ast.PAdd)
    if isAdd&&l==st.StringT&&r==st.StringT{return sourceGhostEmptyMessages().values()}
    mergeErrors:=func()sourceGhostMessagesVector{
        return sourceAssignmentPropertyMessages(n,o.identity.sourceMergeableResultIn(s,l,r))
    }
    switch n.(type){
    case *ast.PAdd,*ast.PSub,*ast.PMul,*ast.PDiv:
        if scopedSourceHasFloatingOperand(l,r){return mergeErrors().values()}
    }
    switch n.(type){
    case *ast.PAdd,*ast.PSub,*ast.PMul,*ast.PMod,*ast.PDiv:
        if l==st.PermissionT||r==st.PermissionT||func()bool{
            contextual:=o.expressions.contextual(s,n)
            return !contextual.IsEmpty()&&contextual.Get()==st.PermissionT
        }(){
            return sourceGhostMessageConcat(assign(l,st.PermissionT,n.GetLeft()),assign(r,st.PermissionT,n.GetRight())).values()
        }
    }
    switch n.(type){
    case *ast.PAdd,*ast.PSub,*ast.PMul,*ast.PMod,*ast.PDiv,*ast.PBitAnd,*ast.PBitOr,*ast.PBitXor,*ast.PBitClear:
        untyped:=o.expressions.untypedIntConst
        lIsInteger:=assign(l,untyped,n.GetLeft())
        rIsInteger:=assign(r,untyped,n.GetRight())
        typesAreMergeable:=mergeErrors()
        var bounds sourceGhostMessagesVector
        if typesAreMergeable.len()==0{
            mergedValue,ok:=o.identity.MergeIn(s,l,r)
            var mergedOption ast.SourceAstOption[st.Type]
            if ok{mergedOption=ast.NewSourceAstSome[st.Type](mergedValue)}else{mergedOption=ast.NewSourceAstNone[st.Type]()}
            merged:=mergedOption.Get()
            bounds=sourceGhostMessageConcat(
                o.sourceIntWithinBoundsIn(s,rt.As[ast.PExpression](n.GetLeft()),merged),
                o.sourceIntWithinBoundsIn(s,rt.As[ast.PExpression](n.GetRight()),merged))
            bounds=sourceGhostMessageConcat(bounds,o.sourceIntWithinBoundsIn(s,n,merged))
        }else{bounds=sourceGhostEmptyMessages()}
        var bitwise sourceGhostMessagesVector
        switch n.(type){
        case *ast.PBitAnd,*ast.PBitOr,*ast.PBitXor,*ast.PBitClear:
            bitwise=sourceGhostMessageConcat(
                sourceGhostError(n,"bitwise operations are not defined for the `integer` type",o.sourceUnboundedIntegerOperandIn(s,n.GetLeft(),l)),
                sourceGhostError(n,"bitwise operations are not defined for the `integer` type",o.sourceUnboundedIntegerOperandIn(s,n.GetRight(),r)))
        default:bitwise=sourceGhostEmptyMessages()
        }
        // Original final ++ chain only after all five val bodies complete.
        out:=sourceGhostMessageConcat(lIsInteger,rIsInteger)
        out=sourceGhostMessageConcat(out,typesAreMergeable)
        out=sourceGhostMessageConcat(out,bounds)
        return sourceGhostMessageConcat(out,bitwise).values()
    default:
        return sourceGhostError(n,fmt.Sprintf("%v and %v are invalid type arguments for %v",l,r,n),true).values()
    }
}

func (o *scopedLocalTypingOwner) sourceOrderedErrorsIn(s *sourcebase.AttributeScope,ty st.Type,n ast.PNode) sourceGhostMessagesVector {
    holds:=false
    if single,ok:=st.Single.Unapply(ty);ok{
        u:=o.underlying.UnderlyingTypeIn(s,single)
        if _,integer:=u.(*st.IntT);integer{holds=true}else if u==st.PermissionT{holds=true}else if _,float:=u.(st.FloatT);float{holds=true}else{holds=u==st.StringT}
    }
    result:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not ordered",ty)},!holds)
    return sourceAssignmentPropertyMessages(n,result)
}

func(o *scopedLocalTypingOwner)comparableTypesIn(s *sourcebase.AttributeScope,l,r st.Type)bool{
    return o.sourceComparableTypesResultIn(s,l,r).Holds()
}
func(o *scopedLocalTypingOwner)sourceComparableTypesResultIn(s *sourcebase.AttributeScope,l,r st.Type)property.ScopedSourcePropertyResult{
    holds:=o.sourceComparableTypesCheckIn(s,l,r)
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: %v is not comparable with %v",l,r)},!holds)
}
func(o *scopedLocalTypingOwner)sourceComparableTypesCheckIn(s *sourcebase.AttributeScope,l,r st.Type)bool{
    // Original nested Single then source assignableTo Boolean property.
    ls,lok:=st.Single.Unapply(l)
    if !lok{return false}
    rs,rok:=st.Single.Unapply(r)
    if !rok{return false}
    if !(o.assignability.SourceAssignableResultIn(s,ls,rs,false).Holds()||o.assignability.SourceAssignableResultIn(s,rs,ls,false).Holds()){return false}
    if o.complexTypes.comparableIn(s,ls)&&o.complexTypes.comparableIn(s,rs){return true}
    return (ls==st.NilType&&o.assignability.sourcePointerLikeIn(s,rs))||(rs==st.NilType&&o.assignability.sourcePointerLikeIn(s,ls))
}

// Original !asExpr(operand).exists(isUntypedIntConst) &&
// operandType == IntT(UnboundedInteger), with fresh RHS only on demand.
func(o *scopedLocalTypingOwner)sourceUnboundedIntegerOperandIn(s *sourcebase.AttributeScope,operand ast.PExpressionOrType,ty st.Type)bool{
    expr,ok:=o.ambiguity.AsExprIn(s,operand)
    if ok&&o.isUntypedIntegerConstIn(s,expr){return false}
    expected:=st.NewIntT(util.UnboundedInteger)
    return scopedHasIntegerKind(ty,expected.Kind())
}

func (t *scopedExprSafety) shiftIn(s *sourcebase.AttributeScope,n ast.PBinaryExp,l,r st.Type,
    assign func(st.Type,st.Type,ast.PNode)sourceGhostMessagesVector,
) sourceGhostMessagesVector {
    o:=t.owner
    _,shiftLeft:=n.(*ast.PShiftLeft)
    untyped:=o.expressions.untypedIntConst
    args:=sourceGhostMessageConcat(assign(l,untyped,n.GetLeft()),assign(r,untyped,n.GetRight()))
    unbounded:=sourceGhostError(n,"shift operations are not defined for the `integer` type",o.sourceUnboundedIntegerOperandIn(s,n.GetLeft(),l))
    if args.len()!=0{return sourceGhostMessageConcat(args,unbounded)}
    value:=o.constants.intConstantEvaluationSourceIn(s,rt.As[ast.PExpression](n.GetRight()))
    if !shiftLeft{
        var constantError sourceGhostMessagesVector
        if !value.IsEmpty(){v:=value.Get();constantError=sourceGhostError(n,fmt.Sprintf("constant %v overflows uint",r),v.Sign()<0)}else{constantError=sourceGhostEmptyMessages()}
        return sourceGhostMessageConcat(unbounded,constantError)
    }
    var mapped ast.SourceAstOption[sourceGhostMessagesVector]
    if value.IsEmpty(){
        mapped=ast.NewSourceAstNone[sourceGhostMessagesVector]()
    }else{
        v:=value.Get()
        lower:=sourceGhostError(n.GetRight(),fmt.Sprintf("constant %v overflows uint",n.GetRight()),v.Sign()<0)
        lUnderlying:=o.underlying.UnderlyingTypeIn(s,o.ambiguity.ExprOrTypeTypeIn(s,n.GetLeft()))
        width:=512
        if i,ok:=lUnderlying.(*st.IntT);ok{
            if b,ok:=i.Kind().(util.BoundedIntegerKind);ok{width=b.NBits()}else if !util.EqualIntegerKinds(i.Kind(),util.UnboundedInteger){
                util.Violation(fmt.Sprintf("unexpected type %v",lUnderlying))
            }
        }else{util.Violation(fmt.Sprintf("unexpected type %v",lUnderlying))}
        upper:=sourceGhostError(n.GetRight(),fmt.Sprintf("shift count %v too large for type %v",n.GetRight(),o.ambiguity.ExprOrTypeTypeIn(s,n.GetLeft())),v.Cmp(big.NewInt(int64(width)))>0)
        mapped=ast.NewSourceAstSome(sourceGhostMessageConcat(lower,upper))
    }
    // Original by-name noMessages after actual Option.map.
    var constantErrors sourceGhostMessagesVector
    if mapped.IsEmpty(){constantErrors=sourceGhostEmptyMessages()}else{constantErrors=mapped.Get()}
    return sourceGhostMessageConcat(unbounded,constantErrors)
}
