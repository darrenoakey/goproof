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
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/util"
)

// IsDef mirrors `override def isDef(n: PIdnUnk) = !isDefinedAt(n, n)` (NameResolution.isDefinedAt).
func (t *TypeInfoImpl) IsDef(n *ast.PIdnUnk) bool { return !t.IsDefinedAt(n, n) }

// PointsToType is trait PointsTo's `pointsToType`.
func (t *TypeInfoImpl) PointsToType() property.Property[ast.PIdnNode] {
	return (&property.PointsTo{Entity: t.Entity().Apply}).PointsToType()
}

// ExprOrType mirrors `def exprOrType(n): Either[PExpression, PType]`.
func (t *TypeInfoImpl) ExprOrType(n ast.PExpressionOrType) (ast.PExpression, ast.PType) {
	switch node := n.(type) {
	case *ast.PNamedOperand:
		if t.PointsToType().Apply(node.Id) {
			return nil, node
		}
		return node, nil
	case *ast.PDeref:
		if expr, _ := t.ExprOrType(node.Base); expr != nil {
			return node, nil
		}
		return nil, node
	case *ast.PDot:
		expr, baseType := t.ExprOrType(node.Base)
		if expr != nil {
			return node, nil
		}
		// check if base is a package qualifier and id points to a type
		switch t.UnderlyingType().Apply(t.SymbType(baseType)).(type) {
		case *st.ImportT, *st.AdtT:
			if t.PointsToType().Apply(node.Id) {
				return nil, node
			}
		}
		return node, nil
	case ast.PExpression:
		return node, nil
	case ast.PType:
		return nil, node
	}
	util.Violation("ExprOrType: unmatched expression-or-type")
	return nil, nil
}

// AsExpr mirrors `def asExpr(n) = exprOrType(n).left.toOption`.
func (t *TypeInfoImpl) AsExpr(n ast.PExpressionOrType) (ast.PExpression, bool) {
	e, _ := t.ExprOrType(n)
	return e, e != nil
}

// AsType mirrors `def asType(n) = exprOrType(n).toOption`.
func (t *TypeInfoImpl) AsType(n ast.PExpressionOrType) (ast.PType, bool) {
	e, typ := t.ExprOrType(n)
	return typ, e == nil && typ != nil
}

// Resolve mirrors `def resolve(n: PExpressionOrType): Option[ap.Pattern]`.
func (t *TypeInfoImpl) Resolve(n ast.PExpressionOrType) (ap.Pattern, bool) {
	switch node := n.(type) {
	case *ast.PNamedOperand:
		switch s := t.Entity().Apply(node.Id).(type) {
		case *st.Import:
			return ap.NewImport(node.Id, s), true
		case st.ActualTypeEntity:
			return ap.NewNamedType(node.Id, s), true
		case st.Variable:
			if g, ok := s.(*st.GlobalVariable); ok {
				return ap.NewGlobalVariable(node.Id, g), true
			}
			return ap.NewLocalVariable(node.Id, s), true
		case st.Constant:
			return ap.NewConstant(node.Id, s), true
		case *st.Function:
			return ap.NewFunction(node.Id, s), true
		case *st.Closure:
			return ap.NewClosure(node.Id, s), true
		case *st.ClosureSpec:
			return ap.NewClosureSpec(node.Id, s), true
		case *st.FPredicate:
			return ap.NewPredicate(node.Id, s), true
		case *st.DomainFunction:
			return ap.NewDomainFunction(node.Id, s), true
		// built-in members
		case *st.BuiltInFunction:
			return ap.NewBuiltInFunction(node.Id, s), true
		case *st.BuiltInFPredicate:
			return ap.NewBuiltInPredicate(node.Id, s), true
		case *st.BuiltInType:
			return ap.NewBuiltInType(node.Id, s), true
		// interface method and predicate when referenced inside of the interface definition
		// (otherwise a receiver would be present)
		case *st.MethodSpec:
			return ap.NewImplicitlyReceivedInterfaceMethod(node.Id, s), true
		case *st.MPredicateSpec:
			return ap.NewImplicitlyReceivedInterfacePredicate(node.Id, s), true
		}
		return nil, false

	case *ast.PDeref:
		expr, typ := t.ExprOrType(node.Base)
		if expr != nil {
			return ap.NewDeref(expr), true
		}
		return ap.NewPointerType(typ), true

	case *ast.PDot:
		// `(exprOrType(n.base), tryDotLookup(n.base, n.id)) match { ... }`, cases in Scala order.
		expr, typ := t.ExprOrType(node.Base)
		left := expr != nil
		m, path, ok := t.TryDotLookup(node.Base, node.Id)
		if !ok {
			return nil, false
		}
		switch s := m.(type) {
		case st.StructMember:
			if left {
				return ap.NewFieldSelection(expr, node.Id, path, s), true
			}
		case st.Method:
			if left {
				return ap.NewReceivedMethod(expr, node.Id, path, s), true
			}
			return ap.NewMethodExpr(typ, node.Id, path, s), true
		case st.MPredicate:
			if left {
				return ap.NewReceivedPredicate(expr, node.Id, path, s), true
			}
			return ap.NewPredicateExpr(typ, node.Id, path, s), true
		case st.AdtMember:
			if left {
				return ap.NewAdtField(expr, node.Id, s), true
			}
		// imported members (also via adt)
		case st.ActualTypeEntity:
			if !left {
				return ap.NewNamedType(node.Id, s), true
			}
		case st.Constant:
			if !left {
				return ap.NewConstant(node.Id, s), true
			}
		case *st.GlobalVariable:
			if !left {
				return ap.NewGlobalVariable(node.Id, s), true
			}
		case *st.Function:
			if !left {
				return ap.NewFunction(node.Id, s), true
			}
		case *st.ClosureSpec:
			if !left {
				return ap.NewClosureSpec(node.Id, s), true
			}
		case *st.FPredicate:
			if !left {
				return ap.NewPredicate(node.Id, s), true
			}
		case *st.DomainFunction:
			if !left {
				return ap.NewDomainFunction(node.Id, s), true
			}
		case *st.AdtClause:
			if !left {
				return ap.NewAdtClause(node.Id, s), true
			}
		// built-in members
		case *st.BuiltInMethod:
			if left {
				return ap.NewBuiltInReceivedMethod(expr, node.Id, path, s), true
			}
			return ap.NewBuiltInMethodExpr(typ, node.Id, path, s), true
		case *st.BuiltInMPredicate:
			if left {
				return ap.NewBuiltInReceivedPredicate(expr, node.Id, path, s), true
			}
			return ap.NewBuiltInPredicateExpr(typ, node.Id, path, s), true
		}
		return nil, false

	case *ast.PInvoke:
		expr, typ := t.ExprOrType(node.Base)
		if typ != nil {
			if node.Args.Len() == 1 {
				return ap.NewConversion(typ, node.Args.Values()[0]), true
			}
			util.Violation("unexpected case reached: type conversion with arguments, expected single argument instead")
			return nil, false
		}
		if p, ok := t.Resolve(expr); ok {
			switch r := p.(type) {
			case *ap.BuiltInType:
				if node.Args.Len() == 1 {
					return ap.NewConversion(r.Symb.Tag.Node(), node.Args.Values()[0]), true
				}
			case ap.FunctionKind:
				return ap.NewFunctionCall(r, node.Args.Values()), true
			case ap.PredicateKind:
				return ap.NewPredicateCall(r, node.Args.Values()), true
			}
		}
		if node.Spec.IsDefined() {
			if _, isFunc := t.ExprType(expr).(*st.FunctionT); isFunc {
				return ap.NewClosureCall(expr, node.Spec.Get(), node.Args.Values()), true
			}
		}
		if predT, isPred := t.ExprType(expr).(*st.PredT); isPred {
			return ap.NewPredExprInstance(expr, node.Args.Values(), predT), true
		}
		return nil, false

	case *ast.PIndexedExp:
		base, typ := t.ExprOrType(node.Base)
		if typ == nil && base != nil {
			return ap.NewIndexedExp(base, node.Index), true
		}
		return nil, false // unknown pattern

	case *ast.PBlankIdentifier:
		return ap.NewBlankIdentifier(node), true
	}
	return nil, false
}
