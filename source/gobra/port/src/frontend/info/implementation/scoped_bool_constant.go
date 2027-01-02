// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ConstantEvaluation.scala:35-82.
package implementation

import (
    "math/big"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

type scopedBoolConstantContext interface {
    boolConstantEvaluationSourceIn(*sourcebase.AttributeScope,ast.PExpression) ast.SourceAstOption[bool]
}

func newScopedBoolConstant(o *scopedLocalTypingOwner) *sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[bool]] {
    a:=&sourcebase.ScopedCachedAttribute[ast.PExpression,ast.SourceAstOption[bool]]{Name:"boolConstantEval",Node:nodeReceiver[ast.PExpression]}
    some:=func(v bool) ast.SourceAstOption[bool] { return ast.NewSourceAstSome(v) }
    none:=ast.NewSourceAstNone[bool]()
    a.Compute=func(s *sourcebase.AttributeScope,n ast.PExpression) ast.SourceAstOption[bool] {
        switch x:=n.(type) {
        case *ast.PBoolLit:
            return some(x.Lit)
        case *ast.PNegation:
            r:=a.ApplyIn(s,x.Operand)
            if !r.IsEmpty(){return some(!r.Get())}
        case ast.PBinaryExp:
            lo:=o.ambiguity.asSourceExprIn(s,x.GetLeft())
            if lo.IsEmpty(){return none}
            l:=lo.Get()
            ro:=o.ambiguity.asSourceExprIn(s,x.GetRight())
            if ro.IsEmpty(){return none}
            r:=ro.Get()
            // Both original aux tuples evaluate both attributes even
            // if the left result is None. Their matched Some is then
            // independently mapped by the outer for-yield.
            boolean:=func(op func(bool,bool)bool)ast.SourceAstOption[bool]{
                left,right:=a.ApplyIn(s,l),a.ApplyIn(s,r)
                pair:=&struct{left,right ast.SourceAstOption[bool]}{left,right}
                if pair.left.IsEmpty()||pair.right.IsEmpty(){return none}
                return some(op(pair.left.Get(),pair.right.Get()))
            }
            integer:=func(op func(int)bool)ast.SourceAstOption[bool]{
                left:=o.constants.intConstantEvaluationSourceIn(s,l)
                right:=o.constants.intConstantEvaluationSourceIn(s,r)
                pair:=&struct{left,right ast.SourceAstOption[*big.Int]}{left,right}
                if pair.left.IsEmpty()||pair.right.IsEmpty(){return none}
                return some(op(pair.left.Get().Cmp(pair.right.Get())))
            }
            outer:=func(inner ast.SourceAstOption[bool])ast.SourceAstOption[bool]{
                if inner.IsEmpty(){return none}
                return some(inner.Get())
            }
            switch x.(type) {
            case *ast.PEquals:
                if o.ExprTypeIn(s,l)==st.BooleanT { return outer(boolean(func(a,b bool) bool { return a==b })) }
                if _,ok:=o.ExprTypeIn(s,l).(*st.IntT); ok { return outer(integer(func(c int) bool { return c==0 })) }
            case *ast.PUnequals:
                if o.ExprTypeIn(s,l)==st.BooleanT { return outer(boolean(func(a,b bool) bool { return a!=b })) }
                if _,ok:=o.ExprTypeIn(s,l).(*st.IntT); ok { return outer(integer(func(c int) bool { return c!=0 })) }
            case *ast.PAnd:
                if o.ExprTypeIn(s,l)==st.BooleanT { return outer(boolean(func(a,b bool) bool { return a && b })) }
            case *ast.POr:
                if o.ExprTypeIn(s,l)==st.BooleanT { return outer(boolean(func(a,b bool) bool { return a || b })) }
            case *ast.PLess:
                if _,ok:=o.ExprTypeIn(s,l).(*st.IntT); ok { return outer(integer(func(c int) bool { return c<0 })) }
            case *ast.PAtMost:
                if _,ok:=o.ExprTypeIn(s,l).(*st.IntT); ok { return outer(integer(func(c int) bool { return c<=0 })) }
            case *ast.PGreater:
                if _,ok:=o.ExprTypeIn(s,l).(*st.IntT); ok { return outer(integer(func(c int) bool { return c>0 })) }
            case *ast.PAtLeast:
                if _,ok:=o.ExprTypeIn(s,l).(*st.IntT); ok { return outer(integer(func(c int) bool { return c>=0 })) }
            }
        case *ast.PNamedOperand:
            if e,ok:=o.EntityIn(s,x.Id).(*st.SingleConstant); ok {
                return e.Context().(scopedBoolConstantContext).boolConstantEvaluationSourceIn(s,e.Exp)
            }
        case *ast.PDot:
            if e,ok:=o.EntityIn(s,x.Id).(*st.SingleConstant); ok {
                // Unlike the named operand branch, Scala uses the current evaluator.
                return a.ApplyIn(s,e.Exp)
            }
        }
        return none
    }
    return a
}

func(o *scopedLocalTypingOwner)boolConstantEvaluationSourceIn(s *sourcebase.AttributeScope,n ast.PExpression)ast.SourceAstOption[bool]{
    return o.boolConstants.ApplyIn(s,n)
}
func (o *scopedLocalTypingOwner) BoolConstantEvaluationIn(s *sourcebase.AttributeScope,n ast.PExpression) (bool,bool) {
    v:=o.boolConstantEvaluationSourceIn(s,n)
    if v.IsEmpty(){return false,false}
    return v.Get(),true
}
