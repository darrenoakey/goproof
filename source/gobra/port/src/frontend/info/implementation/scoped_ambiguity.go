// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/resolution/AmbiguityResolution.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl. Scala's Either[A, B] is returned as two optionals
// (exactly one defined); Option[X] as (X, bool). Case order of every match is preserved.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"fmt"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
    "gobra-direct/viper/rt"
)

type scopedAmbiguity struct {
	entity sourcebase.ScopedEval[ast.PIdnNode, st.Entity]
	symb sourcebase.ScopedEval[ast.PType, st.Type]
	underlying sourcebase.ScopedEval[st.Type, st.Type]
	expr sourcebase.ScopedEval[ast.PExpression, st.Type]
	dot func(*sourcebase.AttributeScope, ast.PExpressionOrType, *ast.PIdnUse) ast.SourceAstOption[*resolution.SourceMemberPathPair]
}

func (a *scopedAmbiguity) pointsToType(s *sourcebase.AttributeScope, n ast.PIdnNode) bool {
	_, ok := a.entity(s, n).(st.TypeEntity)
	return ok
}

// ExprOrTypeTypeIn mirrors ExprTyping.scala:201. The AST class match is
// intentionally not the disambiguated ExprOrTypeIn result.
func (a *scopedAmbiguity) ExprOrTypeTypeIn(s *sourcebase.AttributeScope, n ast.PExpressionOrType) st.Type {
	switch x := n.(type) {
	case ast.PExpression:
		return a.expr(s, x)
	case ast.PType:
		return st.SortT
	default:
		util.Violation(fmt.Sprintf("expected an expression or type, got %v", n))
		return st.UnknownType
	}
}

// Existing native projection only. Each original source call owns its
// actual selected Left/Right case-class object before projection.
func (a *scopedAmbiguity) ExprOrTypeIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType)(ast.PExpression,ast.PType){
    switch value:=a.exprOrTypeSourceIn(s,n).(type){
    case *scopedSourceExprLeft:return value.value,nil
    case *scopedSourceExprRight:return nil,value.value
    default:panic(scopedReceiverCollectionUnavailable{stage:"actual Ambiguity Either projection"})
    }
}

// Existing native Option projection; source callers can retain the actual
// selected Some/None via asSourceExprIn/asSourceTypeIn instead.
func(a *scopedAmbiguity)AsExprIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType)(ast.PExpression,bool){
    value:=a.asSourceExprIn(s,n)
    if value.IsEmpty(){return nil,false}
    return value.Get(),true
}
func(a *scopedAmbiguity)AsTypeIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType)(ast.PType,bool){
    value:=a.asSourceTypeIn(s,n)
    if value.IsEmpty(){return nil,false}
    return value.Get(),true
}

// Resolve mirrors `def resolve(n: PExpressionOrType): Option[ap.Pattern]`.
func (a *scopedAmbiguity) ResolveIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType)(ap.Pattern,bool){
    option:=a.resolveSourceIn(s,n)
    if option.IsEmpty(){return nil,false}
    return option.Get(),true
}

// Original resolve is a def, not an attr: each selected successful
// pattern construction wraps its actual fresh Some, None is canonical.
func (a *scopedAmbiguity) resolveSourceIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType)ast.SourceAstOption[ap.Pattern]{
	switch node := n.(type) {
	case *ast.PNamedOperand:
		switch s := a.entity(s, node.Id).(type) {
		case *st.Import:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewImport(node.Id, s))
		case st.ActualTypeEntity:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewNamedType(node.Id, s))
		case st.Variable:
			if g, ok := s.(*st.GlobalVariable); ok {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewGlobalVariable(node.Id, g))
			}
			return ast.NewSourceAstSome[ap.Pattern](ap.NewLocalVariable(node.Id, s))
		case st.Constant:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewConstant(node.Id, s))
		case *st.Function:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewFunction(node.Id, s))
		case *st.Closure:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewClosure(node.Id, s))
		case *st.ClosureSpec:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewClosureSpec(node.Id, s))
		case *st.FPredicate:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewPredicate(node.Id, s))
		case *st.DomainFunction:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewDomainFunction(node.Id, s))
		// built-in members
		case *st.BuiltInFunction:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewBuiltInFunction(node.Id, s))
		case *st.BuiltInFPredicate:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewBuiltInPredicate(node.Id, s))
		case *st.BuiltInType:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewBuiltInType(node.Id, s))
		// interface method and predicate when referenced inside of the interface definition
		// (otherwise a receiver would be present)
		case *st.MethodSpec:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewImplicitlyReceivedInterfaceMethod(node.Id, s))
		case *st.MPredicateSpec:
			return ast.NewSourceAstSome[ap.Pattern](ap.NewImplicitlyReceivedInterfacePredicate(node.Id, s))
		}
		return ast.NewSourceAstNone[ap.Pattern]()

    case *ast.PDeref:
        switch base:=a.exprOrTypeSourceIn(s,node.Base).(type){
        case *scopedSourceExprLeft:return ast.NewSourceAstSome[ap.Pattern](ap.NewDeref(base.value))
        case *scopedSourceExprRight:return ast.NewSourceAstSome[ap.Pattern](ap.NewPointerType(base.value))
        default:panic(scopedReceiverCollectionUnavailable{stage:"actual Resolve PDeref Either"})
        }

	case *ast.PDot:
		// `(exprOrType(n.base), tryDotLookup(n.base, n.id)) match { ... }`, cases in Scala order.
		base:=a.exprOrTypeSourceIn(s,node.Base)
        // Original lookup Option and its tuple/path source occurrence.
        o:=a.dot(s,node.Base,node.Id)
        if o.IsEmpty(){return ast.NewSourceAstNone[ap.Pattern]()}
        pair:=o.Get()
        m:=pair.Member()
        var expr ast.PExpression
        var typ ast.PType
        left:=false
        switch b:=base.(type){
        case *scopedSourceExprLeft:left=true;expr=b.value
        case *scopedSourceExprRight:typ=b.value
        default:panic(scopedReceiverCollectionUnavailable{stage:"actual Resolve PDot Either"})
        }
		switch s := m.(type) {
		case st.StructMember:
			if left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewSourceFieldSelection(expr, node.Id, pair, s))
			}
		case st.Method:
			if left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewSourceReceivedMethod(expr, node.Id, pair, s))
			}
			return ast.NewSourceAstSome[ap.Pattern](ap.NewSourceMethodExpr(typ, node.Id, pair, s))
		case st.MPredicate:
			if left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewSourceReceivedPredicate(expr, node.Id, pair, s))
			}
			return ast.NewSourceAstSome[ap.Pattern](ap.NewSourcePredicateExpr(typ, node.Id, pair, s))
		case st.AdtMember:
			if left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewAdtField(expr, node.Id, s))
			}
		// imported members (also via adt)
		case st.ActualTypeEntity:
			if !left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewNamedType(node.Id, s))
			}
		case st.Constant:
			if !left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewConstant(node.Id, s))
			}
		case *st.GlobalVariable:
			if !left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewGlobalVariable(node.Id, s))
			}
		case *st.Function:
			if !left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewFunction(node.Id, s))
			}
		case *st.ClosureSpec:
			if !left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewClosureSpec(node.Id, s))
			}
		case *st.FPredicate:
			if !left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewPredicate(node.Id, s))
			}
		case *st.DomainFunction:
			if !left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewDomainFunction(node.Id, s))
			}
		case *st.AdtClause:
			if !left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewAdtClause(node.Id, s))
			}
		// built-in members
		case *st.BuiltInMethod:
			if left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewSourceBuiltInReceivedMethod(expr, node.Id, pair, s))
			}
			return ast.NewSourceAstSome[ap.Pattern](ap.NewSourceBuiltInMethodExpr(typ, node.Id, pair, s))
		case *st.BuiltInMPredicate:
			if left {
				return ast.NewSourceAstSome[ap.Pattern](ap.NewSourceBuiltInReceivedPredicate(expr, node.Id, pair, s))
			}
			return ast.NewSourceAstSome[ap.Pattern](ap.NewSourceBuiltInPredicateExpr(typ, node.Id, pair, s))
		}
		return ast.NewSourceAstNone[ap.Pattern]()

    case *ast.PInvoke:
        switch base:=a.exprOrTypeSourceIn(s,node.Base).(type){
        case *scopedSourceExprRight:
            if node.Args.Len()==1{
                return ast.NewSourceAstSome[ap.Pattern](ap.NewConversion(base.value,node.Args.At(0)))
            }
            util.Violation(fmt.Sprintf("unexpected case reached: type conversion with arguments %v, expected single argument instead",node.Args.Values()))
            return ast.NewSourceAstNone[ap.Pattern]()
        case *scopedSourceExprLeft:
            expr:=base.value
            option:=a.resolveSourceIn(s,expr)
            var pattern ap.Pattern
            if !option.IsEmpty(){pattern=option.Get()}
            if r,ok:=pattern.(*ap.BuiltInType);ok{
                tag:=rt.As[st.BuiltInTypeTag](r.Symb.Tag())
                if node.Args.Len()==1{
                    return ast.NewSourceAstSome[ap.Pattern](ap.NewConversion(tag.Node(),node.Args.At(0)))
                }
            }
            // Original guarded wildcard precedes the FunctionKind and
            // PredicateKind matches even if resolve returned None.
            if node.Spec.IsDefined(){
                if _,isFunc:=a.expr(s,expr).(*st.FunctionT);isFunc{
                    return ast.NewSourceAstSome[ap.Pattern](ap.NewScopedSourceClosureCall(expr,node.Args,node.Spec.Get()))
                }
            }
            switch r:=pattern.(type){
            case ap.FunctionKind:return ast.NewSourceAstSome[ap.Pattern](ap.NewScopedSourceFunctionCall(r,node.Args))
            case ap.PredicateKind:return ast.NewSourceAstSome[ap.Pattern](ap.NewScopedSourcePredicateCall(r,node.Args))
            }
            if _,isPred:=a.expr(s,expr).(*st.PredT);isPred{
                return ast.NewSourceAstSome[ap.Pattern](ap.NewScopedSourcePredExprInstance(expr,node.Args,rt.As[*st.PredT](a.expr(s,expr))))
            }
            return ast.NewSourceAstNone[ap.Pattern]()
        default:panic(scopedReceiverCollectionUnavailable{stage:"actual Resolve PInvoke Either"})
        }
    case *ast.PIndexedExp:
        switch base:=a.exprOrTypeSourceIn(s,node.Base).(type){
        case *scopedSourceExprLeft:return ast.NewSourceAstSome[ap.Pattern](ap.NewIndexedExp(base.value,node.Index))
        case *scopedSourceExprRight:return ast.NewSourceAstNone[ap.Pattern]()
        default:panic(scopedReceiverCollectionUnavailable{stage:"actual Resolve indexed Either"})
        }

	case *ast.PBlankIdentifier:
		return ast.NewSourceAstSome[ap.Pattern](ap.NewBlankIdentifier(node))
	}
	return ast.NewSourceAstNone[ap.Pattern]()
}
