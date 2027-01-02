// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostExprTyping.scala:89-118,193-200,405-442; Enclosing.scala:79-83.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
)

func (t *scopedExprSafety) collectionUpdateIn(s *sourcebase.AttributeScope,n *ast.PGhostCollectionUpdate) []sourcebase.Message {
    o:=t.owner
    mayInit:=o.mayInit.MayInitIn(s,n)
    out:=o.typeSafety.isExpr.OutIn(s,n.Col)
    ty:=o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,n.Col))
    isExpr:=func(e ast.PExpression) []sourcebase.Message { return o.typeSafety.isExpr.OutIn(s,e) }
    assign:=func(e ast.PExpression,k st.Type) []sourcebase.Message {
        return sourceAssignmentPropertyMessages(e,o.assignability.SourceAssignableResultIn(s,o.ExprTypeIn(s,e),k,mayInit)).values()
    }
    switch c:=ty.(type) {
    case *st.SequenceT:
        elem:=c.Elem()
        for _,cl:=range n.Clauses.Values() {
            l:=o.ExprTypeIn(s,cl.Left)
            if _,ok:=l.(*st.IntT); !ok {
                out=scopedAppendMessages(out,sourceGhostError(cl.Left,fmt.Sprintf("expected an integer type but got %v",l),true).values())
                continue
            }
            out=scopedAppendMessages(out,isExpr(cl.Left))
            out=scopedAppendMessages(out,isExpr(cl.Right))
            out=scopedAppendMessages(out,assign(cl.Right,elem))
        }
    case *st.MathMapT:
        key,elem:=c.Key(),c.Elem()
        for _,cl:=range n.Clauses.Values() {
            out=scopedAppendMessages(out,isExpr(cl.Left))
            out=scopedAppendMessages(out,isExpr(cl.Right))
            out=scopedAppendMessages(out,assign(cl.Left,key))
            out=scopedAppendMessages(out,assign(cl.Right,elem))
        }
    default:
        out=scopedAppendMessages(out,sourceGhostError(n.Col,fmt.Sprintf("expected a sequence or mathematical map, but got %v",ty),true).values())
    }
    return out
}

func (t *scopedExprSafety) noExplicitPermissionIn(s *sourcebase.AttributeScope,n,perm ast.PExpression) []sourcebase.Message {
    if _,implicit:=perm.(*ast.PImplicitFullPerm); implicit { return sourcebase.NoMessages() }
    return sourceGhostError(n,"Permission amounts in accessibility predicates (acc) inside pure functions are ignored by Gobra. Thus, they are disallowed.",t.pureMember.ApplyIn(s,n)).values()
}

func (t *scopedExprSafety) accessIn(s *sourcebase.AttributeScope,n *ast.PAccess) []sourcebase.Message {
    o:=t.owner
    mayInit:=o.mayInit.MayInitIn(s,n)
    out:=sourceGhostError(n.Perm,fmt.Sprintf("expected perm or integer division expression, but got %v",n.Perm),
        !o.assignability.sourceAssignableIn(s,o.ExprTypeIn(s,n.Perm),st.PermissionT,mayInit)).values()
    p,_:=o.ambiguity.ResolveIn(s,n.Exp)
    switch p.(type) {
    case *ap.PredicateCall,*ap.PredExprInstance:
    default:
        arg:=o.ExprTypeIn(s,n.Exp)
        one,ok:=st.Single.Unapply(o.underlying.UnderlyingTypeIn(s,arg))
        valid:=false
        if ok {
            switch one.(type) {
            case st.PointerT,*st.SliceT,*st.MapT: valid=true
            default: valid=one==st.NilType
            }
        }
        if !valid{out=scopedAppendMessages(out,sourceGhostError(n,fmt.Sprintf("expected expression with pointer or predicate type, but got %v",arg),true).values())}
    }
    return scopedAppendMessages(out,t.noExplicitPermissionIn(s,n,n.Perm))
}

func (t *scopedExprSafety) predicateAccessIn(s *sourcebase.AttributeScope,n *ast.PPredicateAccess) []sourcebase.Message {
    p,_:=t.owner.ambiguity.ResolveIn(s,n.Pred)
    var out []sourcebase.Message
    switch p.(type) {
    case *ap.PredicateCall,*ap.PredExprInstance:
    default:
        out=sourceGhostError(n,fmt.Sprintf("expected reference, dereference, field selection, or predicate expression instance, but got %v",n.Pred),true).values()
    }
    out=scopedAppendMessages(out,sourceGhostError(n,"Cannot reveal a predicate access.",n.Pred.Reveal).values())
    return scopedAppendMessages(out,t.noExplicitPermissionIn(s,n,n.Perm))
}

func (t *scopedExprSafety) letIn(s *sourcebase.AttributeScope,n *ast.PLet) []sourcebase.Message {
    o:=t.owner
    out:=scopedAppendMessages(o.typeSafety.isExpr.OutIn(s,n.Op),o.IsWeaklyPureExprIn(s,n.Op))
    for _,r:=range n.Ass.Right.Values() { out=scopedAppendMessages(out,o.IsPureExprIn(s,r)) }
    a:=n.Ass
    label:=fmt.Sprintf("expected either as many expressions as variables or a map lookup of the form 'v, ok := m[k]', but got %v",a)
    bad:=property.StrictAssignMode(a.Left.Len(),a.Right.Len())!=property.Single
    if bad && a.Left.Len()==2 && a.Right.Len()==1 {
        if idx,ok:=a.Right.At(0).(*ast.PIndexedExp); ok {
            switch o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,idx.Base)).(type) {
            case *st.MapT,*st.MathMapT: bad=false
            }
        }
    }
    return scopedAppendMessages(out,sourceGhostError(a,label,bad).values())
}
