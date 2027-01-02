// Source: typing/ExprTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

func (t *scopedExprTyping) indexedIn(s *sourcebase.AttributeScope, n *ast.PIndexedExp) st.Type {
	mayInit := t.mayInit(s,n)
	originalBase := t.ExprTypeIn(s,n.Base)
	originalIndex := t.ExprTypeIn(s,n.Index)
	baseType := t.underlying(s,originalBase)
	indexType := t.underlying(s,originalIndex)
    base,baseSingle:=st.Single.Unapply(baseType)
    if baseSingle{
        index,indexSingle:=st.Single.Unapply(indexType)
        if indexSingle{
            isInt:=func()bool{_,ok:=index.(*st.IntT);return ok}
            switch b:=base.(type){
            case *st.ArrayT:
                elem:=b.Elem()
                if isInt(){return elem}
            case st.PointerT:
                if arr,ok:=b.Elem().(*st.ArrayT);ok{
                    elem:=arr.Elem()
                    if isInt(){return elem}
                }
            case *st.SequenceT:
                elem:=b.Elem()
                if isInt(){return elem}
            case *st.SliceT:
                elem:=b.Elem()
                if isInt(){return elem}
            case *st.GhostSliceT:
                elem:=b.Elem()
                if isInt(){return elem}
            case *st.VariadicT:
                elem:=b.Elem()
                if isInt(){return elem}
            }
            if base==st.StringT&&isInt(){return st.NewIntT(util.Byte)}
            switch b:=base.(type){
            case *st.MapT:
                key,elem:=b.Key(),b.Elem()
                if t.assignable(s,originalIndex,key,mayInit)||t.assignable(s,index,key,mayInit){return sourceExprCommaOK(elem)}
            case *st.MathMapT:
                key,elem:=b.Key(),b.Elem()
                if t.assignable(s,originalIndex,key,mayInit)||t.assignable(s,index,key,mayInit){return sourceExprCommaOK(elem)}
            }
            util.Violation(fmt.Sprintf("%v is not a valid index for the the base %v",index,base))
            return nil
        }
    }
    util.Violation(fmt.Sprintf("%v is not a valid index for the the base %v",indexType,baseType))
    return nil
}

// Original InternalSingleMulti(elem, InternalTupleT(Vector(elem, BooleanT))).
func sourceExprCommaOK(value st.Type)st.Type{
    return st.NewInternalSingleMulti(value,st.ScopedSourceNewInternalTupleT(st.ScopedSourceTypeVector2(value,st.BooleanT)))
}

// Original low/high/cap.map(exprType) creates actual source Option values,
// independent and eager in the outer tuple evaluation before matching.
func (t *scopedExprTyping) optionalExprIn(s *sourcebase.AttributeScope,n ast.SourceAstOption[ast.PExpression])ast.SourceAstOption[st.Type]{
    if n.IsEmpty(){return ast.NewSourceAstNone[st.Type]()}
    return ast.NewSourceAstSome(t.ExprTypeIn(s,n.Get()))
}
func scopedOptionalIntType(t ast.SourceAstOption[st.Type])bool{
    if t.IsEmpty(){return true}
    _,integer:=t.Get().(*st.IntT)
    return integer
}
func (t *scopedExprTyping) sliceIn(s *sourcebase.AttributeScope,n *ast.PSliceExp)st.Type{
    original:=t.ExprTypeIn(s,n.Base)
    base:=t.underlying(s,original)
    low:=t.optionalExprIn(s,n.Low)
    high:=t.optionalExprIn(s,n.High)
    cap:=t.optionalExprIn(s,n.Cap)
    switch b:=base.(type){
    case *st.ArrayT:
        elem:=b.Elem()
        if scopedOptionalIntType(low)&&scopedOptionalIntType(high)&&scopedOptionalIntType(cap)&&t.addressable(s,n.Base){return st.NewSliceT(elem)}
    case *st.ActualPointerT:
        if arr,ok:=b.Elem().(*st.ArrayT);ok{
            elem:=arr.Elem()
            if scopedOptionalIntType(low)&&scopedOptionalIntType(high)&&scopedOptionalIntType(cap){return st.NewSliceT(elem)}
        }
    case *st.SequenceT:
        if scopedOptionalIntType(low)&&scopedOptionalIntType(high)&&cap.IsEmpty(){return original}
    case *st.SliceT:
        if scopedOptionalIntType(low)&&scopedOptionalIntType(high)&&scopedOptionalIntType(cap){return original}
    case *st.GhostSliceT:
        if scopedOptionalIntType(low)&&scopedOptionalIntType(high)&&scopedOptionalIntType(cap){return original}
    default:
        if base==st.StringT&&scopedOptionalIntType(low)&&scopedOptionalIntType(high)&&cap.IsEmpty(){return original}
    }
    util.Violation(fmt.Sprintf("invalid slice with base %v and indexes %s, %s, and %s",base,scopedBoundMessage(low),scopedBoundMessage(high),scopedBoundMessage(cap)))
    return nil
}
func scopedBoundMessage(t ast.SourceAstOption[st.Type])string{
    if t.IsEmpty(){return "None"}
    return fmt.Sprintf("Some(%v)",t.Get())
}

func (t *scopedExprTyping) predConstructorIn(s *sourcebase.AttributeScope,n *ast.PPredConstructor) st.Type {
    // Original PPredConstructor(base,args) binds both before resolution.
    base,supplied:=n.Id,n.Args
	var typ st.Type
	switch b := base.(type) {
	case *ast.PFPredBase: typ=t.id(s,b.Id)
	case *ast.PDottedBase:
		p,_:=t.a.ResolveIn(s,b.RecvWithId)
		switch p.(type) {
		case *ap.Predicate,*ap.ReceivedPredicate,*ap.ImplicitlyReceivedInterfacePredicate,*ap.PredicateExpr:
			typ=t.a.ExprOrTypeTypeIn(s,b.RecvWithId)
		default:
			util.Violation(fmt.Sprintf("unexpected base %v for predicate constructor",b))
			return nil
		}
	default:
		util.Violation(fmt.Sprintf("unexpected base %v for predicate constructor",b))
		return nil
	}
	switch fn := typ.(type) {
	case *st.FunctionT:
		if fn.Result()==st.AssertionT {
            if fn.ScopedSourceFunctionVectorMarked(){
                args,known:=fn.ScopedSourceFunctionVector()
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate constructor FunctionT Vector"})}
                return st.ScopedSourceNewPredT(args.ScopedSourceCollectUnapplied(supplied))
            }
            // Previously unmarked FunctionT remains unqualified.
			var unapplied []st.Type
			for i,arg:=range fn.Args() {
				if i<supplied.Len() && !supplied.At(i).IsDefined() { unapplied=append(unapplied,arg) }
			}
			return st.NewPredT(unapplied)
		}
	case *st.AbstractType:
        return st.ScopedSourceEmptyPredT()
	}
	util.Violation(fmt.Sprintf("expected function or AbstractType for base of a predicate constructor but got %v",typ))
	return nil
}
