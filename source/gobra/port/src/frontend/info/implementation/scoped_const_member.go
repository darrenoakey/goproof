// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// MemberTyping.scala wellDefConstSpec; ExprTyping.scala:1164-1177;
// ConstantEvaluation.scala permConstantEval and stringConstantEval.
package implementation

import (
    "fmt"
    "math/big"

    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type scopedConstPermission struct { numerator, denominator *big.Int }

type scopedAdditionalConstants struct {
    strings *sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[util.GoString]]
    permissions *sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[*scopedConstPermission]]
}

func newScopedAdditionalConstants(o *scopedLocalTypingOwner) *scopedAdditionalConstants {
    a := &scopedAdditionalConstants{}
    a.strings = newScopedStringConstant()
    a.permissions = &sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[*scopedConstPermission]]{
        Name:"permConstantEval",Node:nodeReceiver[ast.PExpression],
        Compute:func(s *sourcebase.AttributeScope,n ast.PExpression) ast.SourceAstOption[*scopedConstPermission] {
            switch x := n.(type) {
            case *ast.PDiv:
                left,right:=x.Left,x.Right
                l:=o.constants.intConstantEvaluationSourceIn(s,left)
                if l.IsEmpty(){break}
                dividend:=l.Get()
                r:=o.constants.intConstantEvaluationSourceIn(s,right)
                if !r.IsEmpty(){
                    divisor:=r.Get()
                    return ast.NewSourceAstSome(&scopedConstPermission{dividend,divisor})
                }
            case *ast.PInvoke:
                p:=o.ambiguity.resolveSourceIn(s,x)
                if !p.IsEmpty(){
                    if c,ok:=p.Get().(*ap.Conversion);ok{
                        u:=o.underlying.UnderlyingSourcePIn(s,c.Typ)
                        // Option.contains evaluates the by-value argument
                        // even on None: fresh zero-field source case class.
                        target:=ast.Init(&ast.PPermissionType{})
                        if !u.IsEmpty(){
                            equal,known:=ast.ScopedAstExactProductEqual(u.Get(),target)
                            if !known{panic(scopedReceiverCollectionUnavailable{stage:"permission constant underlying Option.contains"})}
                            if equal{return a.permissions.ApplyIn(s,c.Arg)}
                        }
                    }
                }
            default:
                util.Violation(fmt.Sprintf("Unexpected constant perm expression: %v.",n))
            }
            return ast.NewSourceAstNone[*scopedConstPermission]()
        },
    }
    return a
}

func (o *scopedLocalTypingOwner) wellDefIfConstExprIn(s *sourcebase.AttributeScope,e ast.PExpression) []sourcebase.Message {
    t := o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,e))
    if t == st.BooleanT {
        label:=fmt.Sprintf("expected constant boolean expression, but got %v instead",e)
        value:=o.boolConstantEvaluationSourceIn(s,e)
        return sourceGhostError(e,label,value.IsEmpty()).values()
    }
    // The Scala guard repeats underlyingType on the already unwrapped value,
    // before the StringT and PermissionT matches.
    if _, integer := o.underlying.UnderlyingTypeIn(s,t).(*st.IntT); integer {
        label:=fmt.Sprintf("expected constant int expression, but got %v instead",e)
        value:=o.constants.intConstantEvaluationSourceIn(s,e)
        return sourceGhostError(e,label,value.IsEmpty()).values()
    }
    switch t {
    case st.StringT:
        label:=fmt.Sprintf("expected constant string expression, but got %v instead",e)
        v:=o.additionalConstants.strings.ApplyIn(s,e)
        return sourceGhostError(e,label,v.IsEmpty()).values()
    case st.PermissionT:
        v := o.additionalConstants.permissions.ApplyIn(s,e)
        out := sourceGhostError(e,fmt.Sprintf("expected constant perm expression, but got %v instead",e),v.IsEmpty()).values()
        return scopedAppendMessages(out,sourceGhostError(e,fmt.Sprintf("the divisor of the perm expression %v evaluates to 0",e),!v.IsEmpty()&&v.Get().denominator.Sign()==0).values())
    default:
        return sourceGhostError(e,fmt.Sprintf("expected a constant expression, but got %v instead",e),true).values()
    }
}

func (o *scopedLocalTypingOwner) wellDefOrdinaryConstSpecIn(s *sourcebase.AttributeScope,n *ast.PConstSpec) []sourcebase.Message {
    missing:=sourceGhostError(n,"missing init expr for "+memberTypingVector(n.Left.Values()),n.Right.Len()==0).values()
    mayInit:=o.mayInit.MayInitIn(s,n)
    if len(missing)>0{return missing}
    // Source lazy canAssignInitExpr demands its strict error label
    // before either actual property (even when ultimately successful).
    label:=memberTypingVector(n.Right.Values())+" cannot be assigned to "+memberTypingVector(n.Left.Values())
    left:=st.ScopedSourceMapDefLikeIdTypes(n.Left,func(id ast.PDefLikeId)st.Type{return o.IdTypeIn(s,id)})
    right:=st.ScopedSourceMapInvocationTypes(n.Right,func(e ast.PExpression)st.Type{return o.ExprTypeIn(s,e)})
    holds:=o.assignability.SourceMultiResultIn(s,left,right,mayInit).Holds()
    if !holds{
        leftUnderlying:=st.ScopedSourceMapDefLikeIdTypes(n.Left,func(id ast.PDefLikeId)st.Type{return o.underlying.UnderlyingTypeIn(s,o.IdTypeIn(s,id))})
        rightAgain:=st.ScopedSourceMapInvocationTypes(n.Right,func(e ast.PExpression)st.Type{return o.ExprTypeIn(s,e)})
        holds=o.assignability.SourceMultiResultIn(s,leftUnderlying,rightAgain,mayInit).Holds()
    }
    failure:=sourceGhostError(n,label,!holds).values()
    if len(failure)>0{return failure}
    var out []sourcebase.Message
    for _, e := range n.Right.Values() { out = scopedAppendMessages(out,o.wellDefIfConstExprIn(s,e)) }
    return out
}
