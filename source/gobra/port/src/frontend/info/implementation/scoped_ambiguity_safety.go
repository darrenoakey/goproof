// Source: typing/ExprTyping.scala:36-102,1179-1181 at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	"fmt"
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
    "gobra-direct/viper/rt"
)
type scopedAmbiguitySafety struct {
	parent scopedNodeRelation
	a *scopedAmbiguity
	member sourcebase.ScopedEval[st.TypeMember,st.Type]
	expr sourcebase.ScopedEval[ast.PExpression,st.Type]
	symb sourcebase.ScopedEval[ast.PType,st.Type]
	literal *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.PFunctionLit]]
	wellDef ScopedWellDefinedness[ast.PExpressionAndType]
}

func newScopedAmbiguitySafety(t *scopedAmbiguitySafety,d *sourcebase.Decorators[ast.PNode],children *scopedChildValidity) *scopedAmbiguitySafety {
	t.literal=sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (*ast.PFunctionLit,bool) {
		f,ok:=n.(*ast.PFunctionLit); return f,ok
	})
	t.wellDef=ScopedWellDef("wellDefExprAndType",
		func(s *sourcebase.AttributeScope,n ast.PExpressionAndType) bool { return children.visitChildren(s,n) },
		t.checkIn)
	return t
}
func (t *scopedAmbiguitySafety) inSpec(n ast.PNode) bool {
	p:=t.parent.Apply(n)
	if len(p)==0 { return false }
	_,ok:=p[0].(*ast.PClosureSpecInstance)
	return ok
}
func (t *scopedAmbiguitySafety) rejectSpec(n ast.PNameOrDot) []sourcebase.Message {
	label:="closure spec "+n.String()+" can only be used to specify closures, e.g., in '... as "+n.String()+"' or '... implements "+n.String()+"', but not as an expression"
    return sourceGhostError(n,label,!t.inSpec(n)).values()
}
func (t *scopedAmbiguitySafety) checkIn(s *sourcebase.AttributeScope,n ast.PExpressionAndType) []sourcebase.Message {
	p,_:=t.a.ResolveIn(s,n)
	switch x:=n.(type) {
	case *ast.PNamedOperand:
		switch r:=p.(type) {
		case *ap.Closure:
			label:="expected valid operand, got closure declaration name "+x.String()
            parents:=t.parent.Apply(x)
            if len(parents)==0{panic(rt.NewNoSuchElementException("empty.head"))}
            _,inSpec:=parents[0].(*ast.PClosureSpecInstance)
            bad:=false
            if !inSpec{
                lit:=t.literal.ApplyIn(s,x)
                bad=!lit.Defined || !lit.Value.Id.IsDefined() || lit.Value.Id.Get().Name!=r.Id.Name
            }
            return sourceGhostError(x,label,bad).values()
		case *ap.ClosureSpec: return t.rejectSpec(x)
		default: return sourcebase.NoMessages()
		}
	case *ast.PDeref:
		switch r:=p.(type) {
		case *ap.Deref:
			base:=t.expr(s,r.Base)
			if x,ok:=st.Single.Unapply(base); ok {
				if _,pointer:=x.(st.PointerT); pointer { return sourcebase.NoMessages() }
			}
			return sourceGhostError(n,fmt.Sprintf("expected pointer type but got %v",base),true).values()
		case *ap.PointerType: return sourcebase.NoMessages()
		default: util.Violation("Deref should always resolve to either the deref or pointer type pattern")
		}
	case *ast.PDot:
		switch r:=p.(type) {
		case *ap.FieldSelection,*ap.ReceivedMethod,*ap.ReceivedPredicate,*ap.MethodExpr,*ap.PredicateExpr,
			*ap.Constant,*ap.GlobalVariable,*ap.Function,*ap.NamedType,*ap.BuiltInType,*ap.Predicate,
			*ap.DomainFunction,*ap.AdtClause,*ap.AdtField:
			return sourcebase.NoMessages()
		case *ap.Closure: util.Violation("the name of a function literal should not be accessible from a different package")
		case *ap.ClosureSpec: return t.rejectSpec(x)
		case *ap.BuiltInReceivedMethod:
			return t.builtinIn(s,n,r.Symb,"method",func() st.Type { return t.expr(s,r.Recv) })
		case *ap.BuiltInReceivedPredicate:
			return t.builtinIn(s,n,r.Symb,"mpredicate",func() st.Type { return t.expr(s,r.Recv) })
		case *ap.BuiltInMethodExpr:
			return t.builtinIn(s,n,r.Symb,"method",func() st.Type { return t.symb(s,r.Typ) })
		case *ap.BuiltInPredicateExpr:
			return t.builtinIn(s,n,r.Symb,"mpredicate",func() st.Type { return t.symb(s,r.Typ) })
		default:
			return sourceGhostError(x,"expected field selection, method or predicate with a receiver, method expression, predicate expression, adt constructor or discriminator or destructor, an imported member or a built-in member, but got "+x.String(),true).values()
		}
	default: util.Violation(fmt.Sprintf("unmatched expression-or-type %v",n))
	}
	return nil
}
func (t *scopedAmbiguitySafety) builtinIn(s *sourcebase.AttributeScope,n ast.PExpressionAndType,m st.TypeMember,kind string,recv func() st.Type) []sourcebase.Message {
	ty:=t.member(s,m)
	if b,ok:=ty.(*st.AbstractType); ok {
		return scopedAbstractRuleOf(b).SourceMessagesIn(s,n,st.ScopedSourceTypeVector1(recv()))
	}
	return sourceGhostError(n,fmt.Sprintf("expected an AbstractType for built-in %s but got %v",kind,ty),true).values()
}
