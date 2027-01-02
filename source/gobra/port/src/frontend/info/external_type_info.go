// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/ExternalTypeInfo.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package info

import (
	"math/big"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/info/implementation/typing/ghost/separation"
	"gobra-direct/util"
)

// ExternalTypeInfo mirrors trait ExternalTypeInfo. Scala overloads `typ` four times;
// Go has no overloading, so each overload carries a descriptive name derived from its
// parameter: TypOfMisc, SymbType, TypOfId, TypOfExpr, TypOfBuiltInMemberTag. Method-level
// default arguments (getTransitiveTypeInfos.includeThis) become two methods.
type ExternalTypeInfo interface {
	PkgName() *ast.PPkgDef
	PkgInfo() *frontend.PackageInfo
	DependentTypeInfo() map[frontend.AbstractImport]ExternalTypeInfo
	// GetTransitiveTypeInfos mirrors getTransitiveTypeInfos(includeThis = true).
	GetTransitiveTypeInfos() map[ExternalTypeInfo]struct{}
	// GetTransitiveTypeInfosWith is getTransitiveTypeInfos(includeThis).
	GetTransitiveTypeInfosWith(includeThis bool) map[ExternalTypeInfo]struct{}
	ExternalRegular(n ast.PIdnNode) (st.Regular, bool)
	TryAddressableMethodLikeLookup(typ st.Type, id *ast.PIdnUse) (st.TypeMember, []resolution.MemberPath, bool)
	TryNonAddressableMethodLikeLookup(typ st.Type, id *ast.PIdnUse) (st.TypeMember, []resolution.MemberPath, bool)
	IsParamGhost(param ast.PParameter) bool
	IsUsed(m ast.PMember) bool
	CreateField(decl *ast.PFieldDecl) *st.Field
	CreateEmbbed(decl *ast.PEmbeddedDecl) *st.Embbed
	CreateMethodImpl(decl *ast.PMethodDecl) *st.MethodImpl
	CreateMethodSpec(spec *ast.PMethodSig) *st.MethodSpec
	CreateMPredImpl(decl *ast.PMPredicateDecl) *st.MPredicateImpl
	CreateMPredSpec(spec *ast.PMPredicateSig) *st.MPredicateSpec
	// TypOfMisc mirrors `def typ(misc: PMisc): Type`.
	TypOfMisc(misc ast.PMisc) st.Type
	SymbType(typ ast.PType) st.Type
	DeclaredSymbType(decl ast.PTypeDecl) *st.DeclaredT
	InterfaceSymbType(decl *ast.PInterfaceType) *st.InterfaceT
	AdtClauseSymbType(decl *ast.PAdtClause) *st.AdtClauseT
	// TypOfId mirrors `def typ(id: PIdnNode): Type`.
	TypOfId(id ast.PIdnNode) st.Type
	// TypOfExpr mirrors `def typ(expr: PExpression): Type`.
	TypOfExpr(expr ast.PExpression) st.Type
	// TypOfBuiltInMemberTag mirrors `def typ(expr: BuiltInMemberTag): AbstractType`.
	TypOfBuiltInMemberTag(tag st.BuiltInMemberTag) *st.AbstractType
	ArgGhostTyping(tag st.BuiltInMemberTag, args []st.Type) separation.GhostType
	ReturnGhostTyping(tag st.BuiltInMemberTag, args []st.Type) separation.GhostType
	Scope(n ast.PIdnNode) ast.PScope
	Struct(n ast.PNode) (*st.StructT, bool)
	BoolConstantEvaluation(expr ast.PExpression) (bool, bool)
	IntConstantEvaluation(expr ast.PExpression) (*big.Int, bool)
	PermConstantEvaluation(expr ast.PExpression) (*big.Int, *big.Int, bool)
	StringConstantEvaluation(expr ast.PExpression) (util.GoString, bool)
	IsPureExpression(expr ast.PExpression) bool
	KeyElementIndices(elems []*ast.PKeyedElement) []*big.Int
	GetTypeInfo() TypeInfo
	// LocalMemberSet: member set within a specific context.
	LocalMemberSet(t st.Type) *resolution.AdvancedMemberSet[st.TypeMember]
	LocalInterfaceMethodSet(t *st.InterfaceT) *resolution.AdvancedMemberSet[st.TypeMember]
	// Each returns a snapshot of the corresponding set of structural type pairs.
	LocalRequiredImplements() []ImplementsPair
	LocalGuaranteedImplements() []ImplementsPair
	LocalImplementationProofs() []ImplementationProof
	CodeRoot(n ast.PNode) ast.PCodeRootWithScope
	EnclosingFunction(n ast.PNode) (*ast.PFunctionDecl, bool)
	EnclosingFunctionOrMethod(n ast.PNode) (ast.PFunctionOrMethodDecl, bool)
	EnclosingLabeledLoopNode(label *ast.PLabelUse, n ast.PNode) (ast.PGeneralForStmt, bool)
	EnclosingLoopNode(n ast.PNode) (ast.PGeneralForStmt, bool)
	EnclosingInvariantNode(n ast.PExpression) ast.PExpression
	SamePkgDepsOfGlobalVar(n *st.GlobalVariable) []*st.GlobalVariable
}

// ImplementsPair is one element of Scala's Set[(Type, InterfaceT)]. Both
// components are compared structurally by the producer, not by Go identity.
type ImplementsPair struct {
	Typ st.Type
	Itf *st.InterfaceT
}

// ImplementationProof is one Scala localImplementationProofs tuple.
type ImplementationProof struct {
	Typ    st.Type
	Itf    *st.InterfaceT
	Alias  []string
	Proofs []string
}
