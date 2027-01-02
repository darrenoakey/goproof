// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/TypeInfoImpl.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// Scala composes TypeInfoImpl from about forty traits with the self type
// `this: TypeInfoImpl =>`. Go has no mixins, so TypeInfoImpl is one struct and every trait
// is a file of methods on *TypeInfoImpl in this package; a trait sees the others through
// the receiver, as the self type does. Kiama `lazy val` attributes become fields built on
// first use (sync.Once-guarded accessor methods), preserving lazy evaluation.
package implementation

import (
	"math/big"
	"sync"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/info/implementation/typing/ghost/separation"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// Config is the part of frontend.Config that the type checker implementation reads:
// exactly the members the traits access. The Info package's constructor binding adapts
// final frontend.Config values, whose optional settings already carry their defaults,
// to this option-shaped interface with defined=true.
type Config interface {
	TypeBounds() util.TypeBounds
	RequireTriggers() (bool, bool)
	EnableExperimentalFriendClauses() (bool, bool)
	HyperMode() (bool, bool)
	EnableExperimentalHyperFeatures() (bool, bool)
}

// frontendConfigAdapter binds the final frontend.Config value to TypeInfoImpl's option-shaped interface.
// The final Config already contains defaults, so these values are all defined.
type frontendConfigAdapter struct{ cfg frontend.Config }

func (c frontendConfigAdapter) TypeBounds() util.TypeBounds { return c.cfg.TypeBounds() }
func (c frontendConfigAdapter) RequireTriggers() (bool, bool) {
	return c.cfg.RequireTriggers, true
}
func (c frontendConfigAdapter) EnableExperimentalFriendClauses() (bool, bool) {
	return c.cfg.EnableExperimentalFriendClauses, true
}
func (c frontendConfigAdapter) HyperMode() (bool, bool) { return c.cfg.HyperMode, true }
func (c frontendConfigAdapter) EnableExperimentalHyperFeatures() (bool, bool) {
	return c.cfg.EnableExperimentalHyperFeatures, true
}

// TypeInfoImpl mirrors `class TypeInfoImpl(tree, dependentTypeInfo, isMainContext)(config)
// extends Attribution with TypeInfo with ExternalTypeInfo with ...`.
type TypeInfoImpl struct {
	// Published once by the complete scoped constructor before this object escapes.
	scopedOwner *scopedLocalTypingOwner
	// The concrete receiver is the monitor identity for member lazy vals.
	// This is distinct from the cache-entry creation lock and AST monitors.
	scopedLazyMonitor sourcebase.AttributeNode

	// GhostSeparation is the mixed-in trait of the same name; it provides the GhostClassifier methods.
	*separation.GhostSeparation

	tree               info.GoTree
	dependentTypeInfo  map[frontend.AbstractImport]info.ExternalTypeInfo
	isMainContext      bool
	config             Config
	decorators         *sourcebase.Decorators[ast.PNode]
	externallyAccessed  []ast.PNode

	declaredSymbTypeAttrOnce sync.Once
	declaredSymbTypeAttrValue *sourcebase.CachedAttribute[ast.PTypeDecl, *st.DeclaredT]

	// lazyMu serializes the first construction of the lazy-val attributes of the traits.
	lazyMu sync.Mutex
	// enclosing holds the Enclosing trait's lazy attributes.
	enclosing enclosingAttrs
	// label holds the LabelResolution trait's lazy attributes.
	label labelAttrs
	// nameRes holds the NameResolution trait's lazy attributes.
	nameRes nameResolutionAttrs
	// underlying holds the UnderlyingType trait's lazy attributes.
	underlying underlyingAttrs
	// memberRes holds the MemberResolution trait's lazy attributes.
	memberRes memberResolutionAttrs
	// errors holds the Errors trait's lazy (errors, missingImplProofs) pair.
	errors errorsState
	// typeId holds the TypeIdentity/TypeMerging/Comparability/Convertibility traits' properties.
	typeId typeIdentityAttrs

	// ghost typing (interfaces worker)
	ghostTyping ghostTypingAttrs
	// assign holds the Assignability trait's properties.
	assign assignabilityAttrs
	// addr holds the Addressability trait's attributes.
	addr addressabilityAttrs
	// impl holds the Implements trait's two mutable sets and their lock.
	impl implementsState
	implMu sync.Mutex
	// constEval holds the ConstantEvaluation trait's attributes.
	constEval constantEvalAttrs
	miscTyping miscTypingAttrs
	exprTyping exprTypingAttrs
	typeTyping typeTypingAttrs
	idTyping idTypingAttrs
	globalVarDeclsSortedByPosAttr *sourcebase.CachedAttribute[*ast.PProgram, []*ast.PVarDecl]
	// baseTyping holds the BaseTyping trait's well-definedness/typing values (filled by the typing traits).
	baseTyping baseTypingAttrs
}

// NewTypeInfoImpl mirrors the Scala constructor and `protected val decorators = new Decorators(tree)`.
func NewTypeInfoImpl(tree info.GoTree, dependentTypeInfo map[frontend.AbstractImport]info.ExternalTypeInfo, isMainContext bool, config Config) *TypeInfoImpl {
	t := newTypeInfoShell(tree, dependentTypeInfo, isMainContext, config)
	t.GhostSeparation = separation.NewGhostSeparation(t)
	return t
}

// newTypeInfoShell allocates the one common tree and decorators without
// selecting a ghost implementation. The existing legacy creator still binds
// its existing adapter; the future scoped creator must bind its own graph.
func newTypeInfoShell(tree info.GoTree, dependentTypeInfo map[frontend.AbstractImport]info.ExternalTypeInfo, isMainContext bool, config Config) *TypeInfoImpl {
	return &TypeInfoImpl{
		tree:              tree,
		dependentTypeInfo: dependentTypeInfo,
		isMainContext:     isMainContext,
		config:            config,
		decorators:        sourcebase.NewDecorators[ast.PNode](tree),
	}
}

// Bind the Info package's constructor seam without importing implementation from info.go.
// This keeps the Go package graph acyclic while Gobra imports implementation for registration.
func init() {
	info.NewTypeInfoImpl = func(tree info.GoTree, dependentTypeInfo map[frontend.AbstractImport]info.ExternalTypeInfo, isMainContext bool, config frontend.Config) info.TypeInfoImpl {
		return NewTypeInfoImpl(tree, dependentTypeInfo, isMainContext, frontendConfigAdapter{cfg: config})
	}
}

// Tree mirrors `final val tree`.
func (t *TypeInfoImpl) Tree() info.GoTree { return t.tree }

// DependentTypeInfo mirrors `override final val dependentTypeInfo`.
func (t *TypeInfoImpl) DependentTypeInfo() map[frontend.AbstractImport]info.ExternalTypeInfo {
	return t.dependentTypeInfo
}

// IsMainContext mirrors `val isMainContext`.
func (t *TypeInfoImpl) IsMainContext() bool { return t.isMainContext }

// Config_ exposes `val config` to the traits (Config is the interface type name).
func (t *TypeInfoImpl) Config_() Config { return t.config }

// Decorators exposes `protected val decorators`.
func (t *TypeInfoImpl) Decorators() *sourcebase.Decorators[ast.PNode] { return t.decorators }

// PkgName mirrors `override def pkgName = tree.originalRoot.packageClause.id`.
func (t *TypeInfoImpl) PkgName() *ast.PPkgDef { return t.tree.OriginalRoot().(*ast.PPackage).PackageClause.ID }

// PkgInfo mirrors `override def pkgInfo = tree.originalRoot.info`.
func (t *TypeInfoImpl) PkgInfo() *frontend.PackageInfo {
	return t.tree.OriginalRoot().(*ast.PPackage).Info
}

// TypOfExpr mirrors `override def typ(expr: PExpression) = exprType(expr)` (ExprTyping).
func (t *TypeInfoImpl) TypOfExpr(expr ast.PExpression) st.Type { return t.ExprType(expr) }

// TypOfExprOrType mirrors `typOfExprOrType(expr) = exprOrTypeType(expr)`.
func (t *TypeInfoImpl) TypOfExprOrType(expr ast.PExpressionOrType) st.Type { return t.ExprOrTypeType(expr) }

// TypOfMisc mirrors `typ(misc: PMisc) = miscType(misc)` (MiscTyping).
func (t *TypeInfoImpl) TypOfMisc(misc ast.PMisc) st.Type { return t.MiscType(misc) }

// SymbType mirrors `symbType(typ: PType) = typeSymbType(typ)` (TypeTyping).
func (t *TypeInfoImpl) SymbType(typ ast.PType) st.Type { return t.TypeSymbType(typ) }

// DeclaredSymbType mirrors `declaredSymbType(decl) = declaredSymbTypeAttr(decl)`.
func (t *TypeInfoImpl) DeclaredSymbType(decl ast.PTypeDecl) *st.DeclaredT {
	return t.declaredSymbTypeAttr().Apply(decl)
}

// declaredSymbTypeAttr mirrors `private lazy val declaredSymbTypeAttr = attr(decl => Type.DeclaredT(decl, this))`.
func (t *TypeInfoImpl) declaredSymbTypeAttr() *sourcebase.CachedAttribute[ast.PTypeDecl, *st.DeclaredT] {
	t.declaredSymbTypeAttrOnce.Do(func() {
		t.declaredSymbTypeAttrValue = sourcebase.Attr[ast.PTypeDecl](func(decl ast.PTypeDecl) *st.DeclaredT {
			return st.NewDeclaredT(decl, t)
		})
	})
	return t.declaredSymbTypeAttrValue
}

// TypOfId mirrors `typ(id: PIdnNode) = idType(id)` (IdTyping).
func (t *TypeInfoImpl) TypOfId(id ast.PIdnNode) st.Type { return t.IdType(id) }

// Scope mirrors `scope(n) = enclosingIdScope(n)` (Enclosing).
func (t *TypeInfoImpl) Scope(n ast.PIdnNode) ast.PScope { return t.EnclosingIdScope(n) }

// CodeRoot mirrors `codeRoot(n) = enclosingCodeRoot(n)` (Enclosing).
func (t *TypeInfoImpl) CodeRoot(n ast.PNode) ast.PCodeRootWithScope {
	return t.EnclosingCodeRoot().Apply(n)
}

// EnclosingFunction mirrors `enclosingFunction(n) = tryEnclosingFunction(n)`.
func (t *TypeInfoImpl) EnclosingFunction(n ast.PNode) (*ast.PFunctionDecl, bool) {
	return t.TryEnclosingFunction().Apply(n)()
}

// EnclosingFunctionOrMethod mirrors `enclosingFunctionOrMethod(n) = tryEnclosingFunctionOrMethod(n)`.
func (t *TypeInfoImpl) EnclosingFunctionOrMethod(n ast.PNode) (ast.PFunctionOrMethodDecl, bool) {
	return t.TryEnclosingFunctionOrMethod().Apply(n)()
}

// EnclosingLabeledLoopNode mirrors `enclosingLabeledLoopNode(label, n) = enclosingLabeledLoop(label, n).toOption`.
func (t *TypeInfoImpl) EnclosingLabeledLoopNode(label *ast.PLabelUse, n ast.PNode) (ast.PGeneralForStmt, bool) {
	return t.EnclosingLabeledLoop(label, n)
}

// EnclosingLoopNode mirrors `enclosingLoopNode(n) = enclosingLoopUntilOutline(n).toOption`.
func (t *TypeInfoImpl) EnclosingLoopNode(n ast.PNode) (ast.PGeneralForStmt, bool) {
	return t.EnclosingLoopUntilOutline(n)
}

// EnclosingInvariantNode mirrors `enclosingInvariantNode(n) = enclosingInvariant(n)`.
func (t *TypeInfoImpl) EnclosingInvariantNode(n ast.PExpression) ast.PExpression {
	return t.EnclosingInvariant(n)
}

// SamePkgDepsOfGlobalVar mirrors `samePkgDepsOfGlobalVar(n)`: Right(deps) => deps,
// Left(errs) => violation(...).
func (t *TypeInfoImpl) SamePkgDepsOfGlobalVar(n *st.GlobalVariable) []*st.GlobalVariable {
	deps, errMsg, ok := t.SamePackageDependenciesGlobals(n)
	if !ok {
		util.Violation("found errors while computing dependencies of " + n.String() + ": " + errMsg)
	}
	return deps
}

// Regular mirrors `regular(n) = entity(n) match { case r: Regular => r; case _ => violation }`.
func (t *TypeInfoImpl) Regular(n ast.PIdnNode) st.Regular {
	if r, ok := t.Entity().Apply(n).(st.Regular); ok {
		return r
	}
	util.Violation("found non-regular entity")
	return nil
}

// registerExternallyAccessedEntity mirrors the private helper.
func (t *TypeInfoImpl) registerExternallyAccessedEntity(r st.Regular) st.Regular {
	rep := r.Rep()
	for _, m := range t.externallyAccessed {
		if m == rep {
			return r
		}
	}
	t.externallyAccessed = append(t.externallyAccessed, rep)
	return r
}

// ExternalRegular mirrors `externalRegular(n)`.
func (t *TypeInfoImpl) ExternalRegular(n ast.PIdnNode) (st.Regular, bool) {
	// TODO restrict lookup to members starting with a capital letter
	// `lookup(topLevelEnvironment, n.name, UnknownEntity())` with the default local = false.
	e := st.SymbolEnvironment.Lookup(t.TopLevelEnvironment(), n.GetName(), func() st.Entity {
		return st.NewUnknownEntity()
	}, false)
	if r, isRegular := e.(st.Regular); isRegular {
		return t.registerExternallyAccessedEntity(r), true
	}
	return nil, false
}

// TryAddressableMethodLikeLookup mirrors the override of the same name.
func (t *TypeInfoImpl) TryAddressableMethodLikeLookup(typ st.Type, id *ast.PIdnUse) (st.TypeMember, []resolution.MemberPath, bool) {
	ml, path, ok := t.AddressableMethodSet().Apply(typ).LookupWithPath(id.Name)
	if ok {
		t.registerExternallyAccessedEntity(ml)
	}
	return ml, path, ok
}

// TryNonAddressableMethodLikeLookup mirrors the override of the same name.
func (t *TypeInfoImpl) TryNonAddressableMethodLikeLookup(typ st.Type, id *ast.PIdnUse) (st.TypeMember, []resolution.MemberPath, bool) {
	ml, path, ok := t.NonAddressableMethodSet().Apply(typ).LookupWithPath(id.Name)
	if ok {
		t.registerExternallyAccessedEntity(ml)
	}
	return ml, path, ok
}

// IsUsed mirrors `isUsed(m) = externallyAccessedMembers.contains(m)`.
func (t *TypeInfoImpl) IsUsed(m ast.PMember) bool {
	for _, member := range t.externallyAccessed {
		if any(member) == any(m) {
			return true
		}
	}
	return false
}

// Struct mirrors `struct(n) = enclosingStruct(n).map(structDecl => symbType(structDecl) match { case structT: StructT => structT; case t => violation })`.
func (t *TypeInfoImpl) Struct(n ast.PNode) (*st.StructT, bool) {
	structDecl, ok := t.EnclosingStruct().Apply(n)()
	if !ok {
		return nil, false
	}
	typ := t.SymbType(structDecl)
	if structT, isStruct := typ.(*st.StructT); isStruct {
		return structT, true
	}
	util.Violation("expected struct type, but got " + typ.String())
	return nil, false
}

// BoolConstantEvaluation mirrors `boolConstantEvaluation(expr) = boolConstantEval(expr)`.
func (t *TypeInfoImpl) BoolConstantEvaluation(expr ast.PExpression) (bool, bool) { return t.BoolConstantEval(expr) }

// IntConstantEvaluation mirrors `intConstantEvaluation(expr) = intConstantEval(expr)`.
func (t *TypeInfoImpl) IntConstantEvaluation(expr ast.PExpression) (*big.Int, bool) { return t.IntConstantEval(expr) }

// PermConstantEvaluation mirrors `permConstantEvaluation(expr) = permConstantEval(expr)`.
func (t *TypeInfoImpl) PermConstantEvaluation(expr ast.PExpression) (*big.Int, *big.Int, bool) {
	return t.PermConstantEval(expr)
}

// StringConstantEvaluation mirrors `stringConstantEvaluation(expr) = stringConstantEval(expr)`.
func (t *TypeInfoImpl) StringConstantEvaluation(expr ast.PExpression) (util.GoString, bool) {
	return t.StringConstantEval(expr)
}

// GetTypeInfo mirrors `getTypeInfo = this`.
func (t *TypeInfoImpl) GetTypeInfo() info.TypeInfo { return t }

// IsPureExpression mirrors `isPureExpression(expr) = isPureExpr(expr).isEmpty`.
func (t *TypeInfoImpl) IsPureExpression(expr ast.PExpression) bool { return len(t.isPureExpr(expr)) == 0 }

// GetTransitiveTypeInfos mirrors `getTransitiveTypeInfos(includeThis = true)`.
func (t *TypeInfoImpl) GetTransitiveTypeInfos() map[info.ExternalTypeInfo]struct{} {
	return t.GetTransitiveTypeInfosWith(true)
}

// GetTransitiveTypeInfosWith mirrors `getTransitiveTypeInfos(includeThis)`: the direct
// dependents, each recursively with the default includeThis, plus this when included.
func (t *TypeInfoImpl) GetTransitiveTypeInfosWith(includeThis bool) map[info.ExternalTypeInfo]struct{} {
	direct := make(map[info.ExternalTypeInfo]struct{}, len(t.dependentTypeInfo))
	for _, d := range t.dependentTypeInfo {
		direct[d] = struct{}{}
	}
	dependent := make(map[info.ExternalTypeInfo]struct{})
	for d := range direct {
		for x := range d.GetTransitiveTypeInfos() {
			dependent[x] = struct{}{}
		}
	}
	if includeThis {
		dependent[t] = struct{}{}
	}
	return dependent
}
