// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/TypeInfo.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package info

import (
	"math/big"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/ast/frontend/utility"
	pattern "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/theory"
	"gobra-direct/util"
)

// GoTree mirrors Info.GoTree = Tree[PNode, PPackage]. The tree's root is a PPackage, so
// the relation element type is the package's node type; PPackage is a PNode. Children
// are enumerated by ast/frontend/utility.Subnodes, the port of TreeRelation.treeChildren.
type GoTree = *sourcebase.Tree[ast.PNode]

// NewGoTree mirrors `new GoTree(pkg)`: the tree over the rewritten package, LeaveAlone shape.
func NewGoTree(pkg *ast.PPackage) GoTree {
	return sourcebase.NewTree[ast.PNode](pkg, utility.Subnodes)
}

// TypeInfo mirrors trait TypeInfo extends ExternalTypeInfo. Scala's `def typ` overloads
// are named as in ExternalTypeInfo. `Either[PExpression, PType]` is returned as two
// optionals (exactly one is defined, as Scala's Either guarantees).
type TypeInfo interface {
	ExternalTypeInfo
	TypOfExprOrType(expr ast.PExpressionOrType) st.Type
	Addressability(expr ast.PExpression) theory.Addressability
	AddressableVar(id ast.PIdnNode) theory.Addressability
	Tree() GoTree
	Regular(n ast.PIdnNode) st.Regular
	IsDef(n *ast.PIdnUnk) bool
	IsEffectfulConversion(c *pattern.Conversion) bool
	Resolve(n ast.PExpressionOrType) (pattern.Pattern, bool)
	ExprOrType(n ast.PExpressionOrType) (ast.PExpression, ast.PType)
	MemberSet(t st.Type) *resolution.AdvancedMemberSet[st.TypeMember]
	// GetMember mirrors the trait body `memberSet(t).lookupWithPath(name)`. It is
	// repeated here so the interface can be used through embedding; TypeInfoImpl
	// inherits the same body via GetMemberOf.
	GetMember(t st.Type, name string) (st.TypeMember, []resolution.MemberPath, bool)
	NilType(n *ast.PNilLit) (st.Type, bool)
	InterfaceImplementations() map[*st.InterfaceT]map[st.Type]struct{}
	MissingImplProofs() []MissingImplProof
	FreeVariables(n ast.PNode) []ast.PIdnNode
	FreeModified(n ast.PNode) []ast.PIdnNode
	FreeDeclared(n ast.PNode) []ast.PIdnNode
	CapturedLocalVariables(decl *ast.PClosureDecl) []ast.PIdnNode
	EvalBoolOrFail(exp ast.PExpression) bool
	EvalIntOrFail(exp ast.PExpression) *big.Int
	EvalStringOrFail(exp ast.PExpression) util.GoString
	EvalPermOrFail(exp ast.PExpression) (*big.Int, *big.Int)
	GlobalVarDeclsSortedByDeps() func(*ast.PProgram) []*ast.PVarDecl
}

// MissingImplProof is Scala's (Type, InterfaceT, MethodImpl, MethodSpec).
type MissingImplProof struct {
	Typ   st.Type
	Itf   *st.InterfaceT
	Impl  *st.MethodImpl
	Spec  *st.MethodSpec
}

// GetMemberOf is the trait default `getMember(t, name) = memberSet(t).lookupWithPath(name)`,
// provided as a function so TypeInfoImpl can embed it.
func GetMemberOf(t TypeInfo, typ st.Type, name string) (st.TypeMember, []resolution.MemberPath, bool) {
	return t.MemberSet(typ).LookupWithPath(name)
}
