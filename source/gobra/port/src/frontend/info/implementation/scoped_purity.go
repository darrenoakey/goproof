// Source: typing/ghost/GhostExprTyping.scala:553-771 and typing/ExprTyping.scala:1216-1223,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	"fmt"
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)
type scopedPurity struct {
	a *scopedAmbiguity
	entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity]
	expr sourcebase.ScopedEval[ast.PExpression,st.Type]
	symb sourcebase.ScopedEval[ast.PType,st.Type]
	underlying sourcebase.ScopedEval[st.Type,st.Type]
	syntactic scopedUnderlyingContext
	strong *sourcebase.ScopedCachedAttribute[ast.PExpression,bool]
	weak *sourcebase.ScopedCachedAttribute[ast.PExpression,bool]
}
func newScopedPurity(t *scopedPurity) *scopedPurity {
	cache:=func(name string,strong bool) *sourcebase.ScopedCachedAttribute[ast.PExpression,bool] {
		return &sourcebase.ScopedCachedAttribute[ast.PExpression,bool]{
			Name:name,Node:nodeReceiver[ast.PExpression],
			Compute:func(s *sourcebase.AttributeScope,n ast.PExpression) bool { return t.checkIn(s,n,strong) },
		}
	}
	t.strong=cache("isPureExprAttr",true)
	t.weak=cache("isWeaklyPureExprAttr",false)
	return t
}
func (t *scopedPurity) StrongIn(s *sourcebase.AttributeScope,n ast.PExpression) []sourcebase.Message {
	return sourceGhostError(n,"expected pure expression without permissions, but got "+n.String(),!t.strong.ApplyIn(s,n)).values()
}
func (t *scopedPurity) WeakIn(s *sourcebase.AttributeScope,n ast.PExpression) []sourcebase.Message {
	return sourceGhostError(n,"expected pure expression, but got '"+n.String()+"'",!t.weak.ApplyIn(s,n)).values()
}
func (t *scopedPurity) idIn(s *sourcebase.AttributeScope,n ast.PIdnNode,strong bool) bool {
	switch e:=t.entity(s,n).(type) {
	case st.Constant,st.Variable,*st.Field,*st.Embbed,*st.Function,st.Method,*st.Closure,*st.DomainFunction,st.AdtMember: return true
	case *st.BuiltInFunction: return e.IsPure()
	case *st.BuiltInMethod: return e.IsPure()
	case st.Predicate,*st.BuiltInFPredicate,*st.BuiltInMPredicate: return !strong
	default: return false
	}
}
func (t *scopedPurity) conversionIn(s *sourcebase.AttributeScope,c *ap.Conversion) bool {
	from:=t.underlying(s,t.expr(s,c.Arg))
	to:=t.underlying(s,t.symb(s,c.Typ))
	if sl,ok:=to.(*st.SliceT); from==st.StringT && ok {
		if i,ok:=sl.Elem().(*st.IntT); ok { return util.EqualIntegerKinds(i.Kind(),util.Byte) }
	}
	return false
}
func (t *scopedPurity) checkIn(s *sourcebase.AttributeScope,n ast.PExpression,strong bool) bool {
	goIn:=func(x ast.PExpression) bool { return t.checkIn(s,x,strong) }
	all:=func(xs []ast.PExpression) bool {
		for _,e:=range xs { if !goIn(e) { return false } }
		return true
	}
	asExpr:=func(x ast.PExpressionOrType) bool {
		e,ok:=t.a.AsExprIn(s,x)
		return !ok || goIn(e)
	}
	switch x:=n.(type) {
	case *ast.PNamedOperand: return t.idIn(s,x.Id,strong)
	case *ast.PBlankIdentifier,*ast.PClosureImplements,*ast.PBoolLit,*ast.PIntLit,*ast.PNilLit,*ast.PStringLit,*ast.PFloatLit,*ast.PIota:
		return true
	case *ast.PCompositeLitOrPredConstructor: util.Violation(fmt.Sprintf("unresolved literal/predicate-constructor ambiguity: %v",n))
	case *ast.PMagicWand,*ast.PAccess,*ast.PPredicateAccess: return !strong
	case *ast.PInvoke:
		e,typ:=t.a.ExprOrTypeIn(s,x.Base)
		p,_:=t.a.ResolveIn(s,x)
		switch r:=p.(type) {
		case *ap.Conversion:
			return typ!=nil && !t.conversionIn(s,r) && goIn(r.Arg)
		case *ap.FunctionCall:
            if e==nil||!goIn(e){return false}
            // Original p.args.forall only after pure callee, actual
            // retained Pattern Vector rather than native args projection.
            args,known:=r.ScopedSourceArgs()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual purity function call args Vector"})}
            return all(args.Values())&&r.Callee.IsPure()
		case *ap.ClosureCall:
			if e==nil { return false }
			spec,_:=t.a.ResolveIn(s,x.Spec.Get().Func)
			if cs,ok:=spec.(ap.ClosureSpecTarget); ok {
				return cs.GetSymb().(st.ClosureSpecTarget).IsPure() && goIn(e) && all(x.Args.Values())
			}
			return false
		case *ap.PredicateCall,*ap.PredExprInstance: return e!=nil && !strong
		default: return false
		}
	case *ast.PDot:
		e,_:=t.a.ExprOrTypeIn(s,x.Base)
		return (e==nil || goIn(e)) && t.idIn(s,x.Id,strong)
	case *ast.PReference: return goIn(x.Operand)
	case *ast.PDeref:
		p,_:=t.a.ResolveIn(s,x)
		if d,ok:=p.(*ap.Deref); ok { return goIn(d.Base) }
		return true
	case *ast.PNegation: return goIn(x.Operand)
	case *ast.PBitNegation: return goIn(x.Operand)
	case ast.PBinaryExp:
		l,r:=exprBinaryOperands(x)
		return asExpr(l) && asExpr(r) && isPureBinaryOp(x)
	case *ast.PUnfolding,*ast.PAsserting,*ast.PLet,*ast.POld,*ast.PLabeledOld,*ast.PBefore: return true
	case *ast.PForall: return goIn(x.Body)
	case *ast.PExists: return goIn(x.Body)
	case *ast.PConditional:
        // Original strict Seq(cond,thn,els) arguments before forall.
        cond,thn,els:=x.Cond,x.Thn,x.Els
        return goIn(cond)&&goIn(thn)&&goIn(els)
	case *ast.PImplication:
        left,right:=x.Left,x.Right
        return goIn(left)&&goIn(right)
	case *ast.PLength: return goIn(x.Exp)
	case *ast.PCapacity: return goIn(x.Exp)
	case *ast.PGhostEquals: return goIn(x.Left) && goIn(x.Right)
	case *ast.PGhostUnequals: return goIn(x.Left) && goIn(x.Right)
	case ast.PGhostCollectionExp: return t.collectionIn(s,x,goIn)
	case *ast.PPredConstructor:
        // Actual strict args.flatten completes before any forall callback.
        flattened:=st.ScopedSourceFlattenPredConstructorArgs(x.Args)
        return all(flattened.Values())
	case *ast.PTypeAssertion: return goIn(x.Base)
	case *ast.PTypeOf: return goIn(x.Exp)
	case *ast.PTypeExpr,*ast.PLowContext: return true
	case *ast.PIsComparable: return asExpr(x.Exp)
	case *ast.PLow: return goIn(x.Exp)
	case *ast.PRel: return goIn(x.Exp)
	case *ast.PCompositeLit: return t.compositeIn(s,x)
	case *ast.POptionNone: return true
	case *ast.POptionSome: return goIn(x.Exp)
	case *ast.POptionGet: return goIn(x.Exp)
	case *ast.PMatchExp:
		if !goIn(x.Exp) { return false }
		for _,cl:=range x.Clauses.Values() {
            switch c:=cl.(type) {
            case *ast.PMatchExpCase: if !goIn(c.Exp) { return false }
            case *ast.PMatchExpDefault: if !goIn(c.Exp) { return false }
            default: util.Violation(fmt.Sprintf("unmatched match clause %T",cl))
            }
        }
		return true
	case *ast.PSliceExp:
        base,low,high,cap:=x.Base,x.Low,x.High,x.Cap
        if !goIn(base){return false}
        // Original default immutable Seq(low,high,cap).flatten is strict
        // before forall; private immediate List projection only.
        var flattened []ast.PExpression
        for _,e:=range []ast.SourceAstOption[ast.PExpression]{low,high,cap}{if !e.IsEmpty(){flattened=append(flattened,e.Get())}}
        return all(flattened)
	case *ast.PIndexedExp:
        base,index:=x.Base,x.Index
        return goIn(base)&&goIn(index)
	case *ast.PMake,*ast.PNew,*ast.PReceive: return false
	case *ast.PFunctionLit,*ast.PFullPerm,*ast.PImplicitFullPerm,*ast.PNoPerm,*ast.PWildcardPerm: return true
	case *ast.PUnpackSlice: return goIn(x.Elem)
	default: util.Violation(fmt.Sprintf("unmatched expression in isPure: %T",n))
	}
	return false
}
func (t *scopedPurity) collectionIn(s *sourcebase.AttributeScope,n ast.PGhostCollectionExp,goIn func(ast.PExpression) bool) bool {
	switch x:=n.(type) {
	case *ast.PSequenceAppend: return goIn(x.Left) && goIn(x.Right)
	case *ast.PElem: return goIn(x.Left) && goIn(x.Right)
	case *ast.PMultiplicity: return goIn(x.Left) && goIn(x.Right)
	case *ast.PSubset: return goIn(x.Left) && goIn(x.Right)
	case *ast.PUnion: return goIn(x.Left) && goIn(x.Right)
	case *ast.PIntersection: return goIn(x.Left) && goIn(x.Right)
	case *ast.PSetMinus: return goIn(x.Left) && goIn(x.Right)
	case *ast.PSequenceConversion: return goIn(x.Exp)
	case *ast.PSetConversion: return goIn(x.Exp)
	case *ast.PMultisetConversion: return goIn(x.Exp)
	case *ast.PRangeSequence: return goIn(x.Low) && goIn(x.High)
	case *ast.PGhostCollectionUpdate:
		if !goIn(x.Col) { return false }
		for _,cl:=range x.Clauses.Values() {
			if !t.strong.ApplyIn(s,cl.Left) || !t.strong.ApplyIn(s,cl.Right) { return false }
		}
		return true
	case *ast.PMapKeys: return goIn(x.Exp)
	case *ast.PMapValues: return goIn(x.Exp)
	case *ast.PMathMapConversion: return goIn(x.Exp)
	}
	util.Violation(fmt.Sprintf("unmatched ghost collection in isPure: %T",n))
	return false
}
func (t *scopedPurity) compositeIn(s *sourcebase.AttributeScope,n *ast.PCompositeLit) bool {
	if _,ok:=n.Typ.(*ast.PImplicitSizeArrayType); ok { return true }
	if typ,ok:=n.Typ.(ast.PType); ok {
		r:=t.syntactic.UnderlyingTypeWithCtxPIn(s,typ)
		if r.present {
            // Original extractor specifically requires PLiteralType;
            // otherwise the outer original literal type is reported.
            literal,ok:=r.typ.(ast.PLiteralType)
            if !ok{util.Violation(fmt.Sprintf("Unexpected literal type %v",n.Typ));return false}
			switch x:=literal.(type) {
			case *ast.PGhostSliceType,*ast.PMapType,*ast.PSliceType: return false
			case *ast.PAdtType,*ast.PDomainType,*ast.PMathematicalMapType,*ast.PMultisetType,*ast.POptionType,*ast.PSequenceType,*ast.PSetType,
				*ast.PExplicitGhostStructType,*ast.PArrayType,*ast.PStructType: return true
			case *ast.PNamedOperand,*ast.PDot:
				util.Violation(fmt.Sprintf("Unexpected underlying type %v",x))
			default: util.Violation(fmt.Sprintf("Unexpected literal type %v",x))
			}
		}
	}
	util.Violation(fmt.Sprintf("Unexpected literal type %v",n.Typ))
	return false
}
