// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/base/SymbolTable.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// The Scala object mixes a lattice of sealed traits into its case classes. Every sealed
// trait becomes a Go interface carrying the trait's abstract members, with a marker
// method isX(). A case class is a struct that embeds the marker of EVERY trait named in
// its Scala extends/with clause (exactly as written upstream), so a type assertion on any
// supertype succeeds like a Scala pattern `case _: X`. Each marker provides only its own
// isX, plus the trait body it defines in Scala: IsError = false for every trait under
// Regular, and Ghost = true for GhostRegular. Bodies Scala overrides per class (rep,
// ghost, addressable, toString, isPure) are transcribed per struct from the Scala class.
package base

import (
	"sync"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
)

// Entity is Kiama's abstract class Entity, imported by SymbolTable.
type Entity = sourcebase.Entity

// ExternalTypeInfo is the context of an entity: the part of
// viper.gobra.frontend.info.ExternalTypeInfo that SymbolTable uses. Scala lets the base
// package reference that trait; Go cannot have base <-> info import each other, so the
// trait in package info satisfies this interface, which declares exactly what
// SymbolTable needs.
type ExternalTypeInfo interface {
	InterfaceSymbType(decl *ast.PInterfaceType) *InterfaceT
}

// ErrorEntity mirrors sealed trait ErrorEntity.
type ErrorEntity interface {
	Entity
	isErrorEntity()
}

type errorEntityMarker struct{}

func (errorEntityMarker) isErrorEntity() {}
// Scala: ErrorEntity overrides isError = true (SymbolTable.scala:23).
func (errorEntityMarker) IsError() bool { return true }

// Regular mirrors sealed trait Regular.
type Regular interface {
	Entity
	Rep() ast.PNode
	Ghost() bool
	Context() ExternalTypeInfo
	isRegular()
}

type regularMarker struct{}

func (regularMarker) isRegular() {}
func (regularMarker) IsError() bool { return false }

// ActualRegular mirrors sealed trait ActualRegular.
type ActualRegular interface {
	Regular
	isActualRegular()
}

type actualRegularMarker struct { regularMarker }

func (actualRegularMarker) isActualRegular() {}

// DataEntity mirrors sealed trait DataEntity.
type DataEntity interface {
	Regular
	isDataEntity()
}

type dataEntityMarker struct { regularMarker }

func (dataEntityMarker) isDataEntity() {}

// ActualDataEntity mirrors sealed trait ActualDataEntity.
type ActualDataEntity interface {
	DataEntity
	ActualRegular
	isActualDataEntity()
}

type actualDataEntityMarker struct { dataEntityMarker; actualRegularMarker }

func (actualDataEntityMarker) isActualDataEntity() {}

// WithArguments mirrors sealed trait WithArguments.
type WithArguments interface {
	Args() []ast.PParameter
	Context() ExternalTypeInfo
	isWithArguments()
}

type withArgumentsMarker struct{}

func (withArgumentsMarker) isWithArguments() {}

// WithResult mirrors sealed trait WithResult.
type WithResult interface {
	Result() *ast.PResult
	Context() ExternalTypeInfo
	isWithResult()
}

type withResultMarker struct{}

func (withResultMarker) isWithResult() {}

// ClosureSpecTarget mirrors sealed trait ClosureSpecTarget.
type ClosureSpecTarget interface {
	DataEntity
	WithArguments
	WithResult
	Spec() *ast.PFunctionSpec
	IsPure() bool
	SpecifiesGhostClosures() bool
	isClosureSpecTarget()
}

type closureSpecTargetMarker struct { dataEntityMarker; withArgumentsMarker; withResultMarker }

func (closureSpecTargetMarker) isClosureSpecTarget() {}

// Constant mirrors sealed trait Constant.
type Constant interface {
	DataEntity
	Decl() *ast.PConstSpec
	isConstant()
}

type constantMarker struct { dataEntityMarker }

func (constantMarker) isConstant() {}

// ActualConstant mirrors sealed trait ActualConstant.
type ActualConstant interface {
	Constant
	ActualDataEntity
	isActualConstant()
}

type actualConstantMarker struct { constantMarker; actualDataEntityMarker }

func (actualConstantMarker) isActualConstant() {}

// Variable mirrors sealed trait Variable.
type Variable interface {
	DataEntity
	Addressable() bool
	isVariable()
}

type variableMarker struct { dataEntityMarker }

func (variableMarker) isVariable() {}

// ActualVariable mirrors sealed trait ActualVariable.
type ActualVariable interface {
	Variable
	ActualDataEntity
	isActualVariable()
}

type actualVariableMarker struct { variableMarker; actualDataEntityMarker }

func (actualVariableMarker) isActualVariable() {}

// TypeEntity mirrors sealed trait TypeEntity.
type TypeEntity interface {
	Regular
	isTypeEntity()
}

type typeEntityMarker struct { regularMarker }

func (typeEntityMarker) isTypeEntity() {}

// ActualTypeEntity mirrors sealed trait ActualTypeEntity.
type ActualTypeEntity interface {
	TypeEntity
	ActualRegular
	TypeDecl() ast.PTypeDecl
	isActualTypeEntity()
}

type actualTypeEntityMarker struct { typeEntityMarker; actualRegularMarker }

func (actualTypeEntityMarker) isActualTypeEntity() {}

// TypeMember mirrors sealed trait TypeMember.
type TypeMember interface {
	Regular
	AttributeNode() *sourcebase.AttributeNode
	isTypeMember()
}

// A concrete TypeMember carries one monitor despite the Scala trait diamonds.
type symbolAttributeMonitor struct {
	once sync.Once
	cell *sourcebase.AttributeNode
}
func (m *symbolAttributeMonitor) AttributeNode() *sourcebase.AttributeNode {
	m.once.Do(func() { m.cell = &sourcebase.AttributeNode{} })
	return m.cell
}

type typeMemberMarker struct { regularMarker }

func (typeMemberMarker) isTypeMember() {}

// ActualTypeMember mirrors sealed trait ActualTypeMember.
type ActualTypeMember interface {
	TypeMember
	ActualRegular
	isActualTypeMember()
}

type actualTypeMemberMarker struct { typeMemberMarker; actualRegularMarker }

func (actualTypeMemberMarker) isActualTypeMember() {}

// StructMember mirrors sealed trait StructMember.
type StructMember interface {
	TypeMember
	isStructMember()
}

type structMemberMarker struct { typeMemberMarker }

func (structMemberMarker) isStructMember() {}

// ActualStructMember mirrors sealed trait ActualStructMember.
type ActualStructMember interface {
	StructMember
	ActualTypeMember
	isActualStructMember()
}

type actualStructMemberMarker struct { structMemberMarker; actualTypeMemberMarker }

func (actualStructMemberMarker) isActualStructMember() {}

// MethodLike mirrors sealed trait MethodLike.
type MethodLike interface {
	TypeMember
	WithArguments
	isMethodLike()
}

type methodLikeMarker struct { typeMemberMarker; withArgumentsMarker }

func (methodLikeMarker) isMethodLike() {}

// Method mirrors sealed trait Method.
type Method interface {
	MethodLike
	ActualTypeMember
	WithResult
	IsPure() bool
	IsAtomic() bool
	isMethod()
}

type methodMarker struct { methodLikeMarker; actualTypeMemberMarker; withResultMarker }

func (methodMarker) isMethod() {}

// GhostRegular mirrors sealed trait GhostRegular.
type GhostRegular interface {
	Regular
	isGhostRegular()
}

type ghostRegularMarker struct { regularMarker }

func (ghostRegularMarker) isGhostRegular() {}
func (ghostRegularMarker) Ghost() bool { return true }

// GhostDataEntity mirrors sealed trait GhostDataEntity.
type GhostDataEntity interface {
	DataEntity
	GhostRegular
	isGhostDataEntity()
}

type ghostDataEntityMarker struct { dataEntityMarker; ghostRegularMarker }

func (ghostDataEntityMarker) isGhostDataEntity() {}

// Predicate mirrors sealed trait Predicate.
type Predicate interface {
	GhostDataEntity
	WithArguments
	isPredicate()
}

type predicateMarker struct { ghostDataEntityMarker; withArgumentsMarker }

func (predicateMarker) isPredicate() {}

// GhostConstant mirrors sealed trait GhostConstant.
type GhostConstant interface {
	Constant
	GhostDataEntity
	isGhostConstant()
}

type ghostConstantMarker struct { constantMarker; ghostDataEntityMarker }

func (ghostConstantMarker) isGhostConstant() {}

// GhostVariable mirrors sealed trait GhostVariable.
type GhostVariable interface {
	Variable
	GhostDataEntity
	isGhostVariable()
}

type ghostVariableMarker struct { variableMarker; ghostDataEntityMarker }

func (ghostVariableMarker) isGhostVariable() {}

// GhostTypeMember mirrors sealed trait GhostTypeMember.
type GhostTypeMember interface {
	TypeMember
	GhostRegular
	isGhostTypeMember()
}

type ghostTypeMemberMarker struct { typeMemberMarker; ghostRegularMarker }

func (ghostTypeMemberMarker) isGhostTypeMember() {}

// MPredicate mirrors sealed trait MPredicate.
type MPredicate interface {
	MethodLike
	GhostTypeMember
	Predicate
	isMPredicate()
}

type mPredicateMarker struct { methodLikeMarker; ghostTypeMemberMarker; predicateMarker }

func (mPredicateMarker) isMPredicate() {}

// GhostStructMember mirrors sealed trait GhostStructMember.
type GhostStructMember interface {
	StructMember
	GhostTypeMember
	isGhostStructMember()
}

type ghostStructMemberMarker struct { structMemberMarker; ghostTypeMemberMarker }

func (ghostStructMemberMarker) isGhostStructMember() {}

// AdtMember mirrors sealed trait AdtMember.
type AdtMember interface {
	GhostTypeMember
	GetName() string
	isAdtMember()
}

type adtMemberMarker struct { ghostTypeMemberMarker }

func (adtMemberMarker) isAdtMember() {}

// BuiltInEntity mirrors sealed trait BuiltInEntity.
type BuiltInEntity interface {
	Regular
	Tag() BuiltInMemberTag
	isBuiltInEntity()
}

type builtInEntityMarker struct { regularMarker }

func (builtInEntityMarker) isBuiltInEntity() {}

// BuiltInActualEntity mirrors sealed trait BuiltInActualEntity.
type BuiltInActualEntity interface {
	BuiltInEntity
	ActualRegular
	isBuiltInActualEntity()
}

type builtInActualEntityMarker struct { builtInEntityMarker; actualRegularMarker }

func (builtInActualEntityMarker) isBuiltInActualEntity() {}

// BuiltInMethodLike mirrors sealed trait BuiltInMethodLike.
type BuiltInMethodLike interface {
	BuiltInEntity
	TypeMember
	isBuiltInMethodLike()
}

type builtInMethodLikeMarker struct { builtInEntityMarker; typeMemberMarker }

func (builtInMethodLikeMarker) isBuiltInMethodLike() {}

// BuiltInPredicate mirrors sealed trait BuiltInPredicate.
type BuiltInPredicate interface {
	BuiltInEntity
	GhostRegular
	isBuiltInPredicate()
}

type builtInPredicateMarker struct { builtInEntityMarker; ghostRegularMarker }

func (builtInPredicateMarker) isBuiltInPredicate() {}

// entityBase supplies Kiama's default `isError = false` for entities outside the
// Regular lattice.
type entityBase struct{}

func (entityBase) IsError() bool { return false }

// regularToString supplies Regular's `override def toString = rep.formattedShort`.
func regularToString(r Regular) string { return r.Rep().FormattedShort() }

// MultipleEntity: a name for which more than one declaration has been seen.
type MultipleEntity struct {
	errorEntityMarker
}

func NewMultipleEntity() *MultipleEntity { return &MultipleEntity{} }
func (*MultipleEntity) String() string { return "multiple entities" }

// UnknownEntity: a name whose declaration is missing.
type UnknownEntity struct {
	errorEntityMarker
}

func NewUnknownEntity() *UnknownEntity { return &UnknownEntity{} }
func (*UnknownEntity) String() string { return "unknown" }

// ErrorMsgEntity is a special entity that provides an error message.
type ErrorMsgEntity struct {
	errorEntityMarker
	Msg []sourcebase.Message
}

func NewErrorMsgEntity(Msg []sourcebase.Message) *ErrorMsgEntity {
	return &ErrorMsgEntity{Msg: Msg}
}

func (e *ErrorMsgEntity) Messages() []sourcebase.Message { return append([]sourcebase.Message(nil), e.Msg...) }

// Function mirrors case class Function extends ActualDataEntity with WithArguments with WithResult.
type Function struct {
    sourceSignature *sourceCallableSignature
	actualDataEntityMarker
	withArgumentsMarker
	withResultMarker
	Decl *ast.PFunctionDecl
	ghost bool
	context ExternalTypeInfo
}

func NewFunction(decl *ast.PFunctionDecl, ghost bool, context ExternalTypeInfo) *Function {
	return &Function{Decl: decl, ghost: ghost, context: context}
}

func (e *Function) Rep() ast.PNode { return e.Decl }
func (e *Function) Args() []ast.PParameter {
    if e.sourceSignature!=nil{return e.ScopedSourceArgsVector().Values()}
    return e.Decl.Args.Values()
}
func (e *Function) Result() *ast.PResult {
    if e.sourceSignature!=nil{return e.sourceSignature.bound(e,e.Decl).result}
    return e.Decl.Result
}
func (e *Function) Ghost() bool { return e.ghost }
func (e *Function) Context() ExternalTypeInfo { return e.context }
func (e *Function) IsPure() bool { return e.Decl.Spec.IsPure }
func (e *Function) IsOpaque() bool { return e.Decl.Spec.IsOpaque }
func (e *Function) String() string { return regularToString(e) }

// Closure mirrors case class Closure extends ActualDataEntity with ClosureSpecTarget.
type Closure struct {
    sourceSignature *sourceCallableSignature
	actualDataEntityMarker
	closureSpecTargetMarker
	Lit *ast.PFunctionLit
	ghost bool
	context ExternalTypeInfo
	args ast.SourceParameterVector // Source body val args = lit.args; not a product field.
}

func NewClosure(lit *ast.PFunctionLit, ghost bool, context ExternalTypeInfo) *Closure {
	return &Closure{Lit: lit, ghost: ghost, context: context, args: lit.RetainedArgs()}
}

func (e *Closure) Rep() ast.PNode { return e.Lit }
func (e *Closure) Args() []ast.PParameter {
    if e.sourceSignature!=nil{return e.ScopedSourceArgsVector().Values()}
    return e.args.Values()
}
func (e *Closure) Result() *ast.PResult {
    if e.sourceSignature!=nil{return e.sourceSignature.bound(e,e.Lit).result}
    return e.Lit.Decl.Result
}
func (e *Closure) Spec() *ast.PFunctionSpec { return e.Lit.Decl.Spec }
func (e *Closure) Ghost() bool { return e.ghost }
func (e *Closure) Context() ExternalTypeInfo { return e.context }
// IsPure is ClosureSpecTarget default `spec.isPure`.
func (e *Closure) IsPure() bool { return e.Spec().IsPure }
// SpecifiesGhostClosures: a ghost function literal is a ghost closure.
func (e *Closure) SpecifiesGhostClosures() bool { return e.ghost }
func (e *Closure) String() string { return regularToString(e) }

// SingleConstant mirrors case class SingleConstant extends ActualConstant.
type SingleConstant struct {
	actualConstantMarker
	decl *ast.PConstSpec
	IdDef *ast.PIdnDef
	Exp ast.PExpression
	Opt ast.SourceAstOption[ast.PType]
	ghost bool
	context ExternalTypeInfo
}

func NewSingleConstant(decl *ast.PConstSpec, idDef *ast.PIdnDef, exp ast.PExpression, opt ast.SourceAstOption[ast.PType], ghost bool, context ExternalTypeInfo) *SingleConstant {
	return &SingleConstant{decl: decl, IdDef: idDef, Exp: exp, Opt: opt, ghost: ghost, context: context}
}

func (e *SingleConstant) Decl() *ast.PConstSpec { return e.decl }
func (e *SingleConstant) Rep() ast.PNode { return e.decl }
func (e *SingleConstant) Ghost() bool { return e.ghost }
func (e *SingleConstant) Context() ExternalTypeInfo { return e.context }
func (e *SingleConstant) String() string { return regularToString(e) }

// SingleLocalVariable mirrors case class SingleLocalVariable extends ActualVariable.
type SingleLocalVariable struct {
	actualVariableMarker
	exp ast.SourceAstOption[ast.PExpression]
	opt ast.SourceAstOption[ast.PType]
	rep ast.PNode
	ghost bool
	addressable bool
	context ExternalTypeInfo
}

func NewSingleLocalVariable(exp ast.SourceAstOption[ast.PExpression], opt ast.SourceAstOption[ast.PType], rep ast.PNode, ghost bool, addressable bool, context ExternalTypeInfo) *SingleLocalVariable {
	// Scala requires exp.isDefined || opt.isDefined; the constructor enforces it.
	if !exp.IsDefined() && !opt.IsDefined() {
		panic("require failed: exp.isDefined || opt.isDefined")
	}
	return &SingleLocalVariable{exp: exp, opt: opt, rep: rep, ghost: ghost, addressable: addressable, context: context}
}

func (e *SingleLocalVariable) Exp() ast.SourceAstOption[ast.PExpression] { return e.exp }
func (e *SingleLocalVariable) Opt() ast.SourceAstOption[ast.PType] { return e.opt }
func (e *SingleLocalVariable) Rep() ast.PNode { return e.rep }
func (e *SingleLocalVariable) Ghost() bool { return e.ghost }
func (e *SingleLocalVariable) Addressable() bool { return e.addressable }
func (e *SingleLocalVariable) Context() ExternalTypeInfo { return e.context }
func (e *SingleLocalVariable) String() string { return regularToString(e) }

// MultiLocalVariable mirrors case class MultiLocalVariable extends ActualVariable.
type MultiLocalVariable struct {
	actualVariableMarker
	Idx int
	Exp ast.PExpression
	ghost bool
	addressable bool
	context ExternalTypeInfo
}

func NewMultiLocalVariable(idx int, exp ast.PExpression, ghost bool, addressable bool, context ExternalTypeInfo) *MultiLocalVariable {
	return &MultiLocalVariable{Idx: idx, Exp: exp, ghost: ghost, addressable: addressable, context: context}
}

func (e *MultiLocalVariable) Rep() ast.PNode { return e.Exp }
func (e *MultiLocalVariable) Ghost() bool { return e.ghost }
func (e *MultiLocalVariable) Addressable() bool { return e.addressable }
func (e *MultiLocalVariable) Context() ExternalTypeInfo { return e.context }
func (e *MultiLocalVariable) String() string { return regularToString(e) }

// GlobalVariable mirrors case class GlobalVariable extends ActualVariable.
type GlobalVariable struct {
	actualVariableMarker
	Decl *ast.PVarDecl
	Idx int
	ExpOpt ast.SourceAstOption[ast.PExpression]
	TypOpt ast.SourceAstOption[ast.PType]
	ghost bool
	addressable bool
	IsSingleModeDecl bool
	context ExternalTypeInfo
}

func NewGlobalVariable(decl *ast.PVarDecl, idx int, expOpt ast.SourceAstOption[ast.PExpression], typOpt ast.SourceAstOption[ast.PType], ghost bool, addressable bool, isSingleModeDecl bool, context ExternalTypeInfo) *GlobalVariable {
	// Scala requires expOpt.isDefined || typOpt.isDefined and 0 <= idx < decl.left.length.
	if !expOpt.IsDefined() && !typOpt.IsDefined() {
		panic("require failed: expOpt.isDefined || typOpt.isDefined")
	}
	if !(0 <= idx && idx < decl.Left.Len()) {
		panic("require failed: 0 <= idx && idx < decl.left.length")
	}
	return &GlobalVariable{Decl: decl, Idx: idx, ExpOpt: expOpt, TypOpt: typOpt, ghost: ghost, addressable: addressable, IsSingleModeDecl: isSingleModeDecl, context: context}
}

func (e *GlobalVariable) Rep() ast.PNode { return e.Decl }
func (e *GlobalVariable) Ghost() bool { return e.ghost }
func (e *GlobalVariable) Addressable() bool { return e.addressable }
func (e *GlobalVariable) Context() ExternalTypeInfo { return e.context }
func (e *GlobalVariable) Id() ast.PDefLikeId { return e.Decl.Left.At(e.Idx) }
func (e *GlobalVariable) String() string { return regularToString(e) }

// Wildcard mirrors case class Wildcard extends ActualRegular with ActualDataEntity.
type Wildcard struct {
	actualRegularMarker
	actualDataEntityMarker
	Decl *ast.PWildcard
	context ExternalTypeInfo
}

func NewWildcard(decl *ast.PWildcard, context ExternalTypeInfo) *Wildcard {
	return &Wildcard{Decl: decl, context: context}
}

func (e *Wildcard) Rep() ast.PNode { return e.Decl }
func (e *Wildcard) Ghost() bool { return false }
func (e *Wildcard) Context() ExternalTypeInfo { return e.context }
func (e *Wildcard) String() string { return regularToString(e) }

// InParameter mirrors case class InParameter extends ActualVariable.
type InParameter struct {
	actualVariableMarker
	Decl *ast.PNamedParameter
	ghost bool
	addressable bool
	context ExternalTypeInfo
}

func NewInParameter(decl *ast.PNamedParameter, ghost bool, addressable bool, context ExternalTypeInfo) *InParameter {
	return &InParameter{Decl: decl, ghost: ghost, addressable: addressable, context: context}
}

func (e *InParameter) Rep() ast.PNode { return e.Decl }
func (e *InParameter) Ghost() bool { return e.ghost }
func (e *InParameter) Addressable() bool { return e.addressable }
func (e *InParameter) Context() ExternalTypeInfo { return e.context }
func (e *InParameter) String() string { return regularToString(e) }

// ReceiverParameter mirrors case class ReceiverParameter extends ActualVariable.
type ReceiverParameter struct {
	actualVariableMarker
	Decl *ast.PNamedReceiver
	ghost bool
	addressable bool
	context ExternalTypeInfo
}

func NewReceiverParameter(decl *ast.PNamedReceiver, ghost bool, addressable bool, context ExternalTypeInfo) *ReceiverParameter {
	return &ReceiverParameter{Decl: decl, ghost: ghost, addressable: addressable, context: context}
}

func (e *ReceiverParameter) Rep() ast.PNode { return e.Decl }
func (e *ReceiverParameter) Ghost() bool { return e.ghost }
func (e *ReceiverParameter) Addressable() bool { return e.addressable }
func (e *ReceiverParameter) Context() ExternalTypeInfo { return e.context }
func (e *ReceiverParameter) String() string { return regularToString(e) }

// OutParameter mirrors case class OutParameter extends ActualVariable.
type OutParameter struct {
	actualVariableMarker
	Decl *ast.PNamedParameter
	ghost bool
	addressable bool
	context ExternalTypeInfo
}

func NewOutParameter(decl *ast.PNamedParameter, ghost bool, addressable bool, context ExternalTypeInfo) *OutParameter {
	return &OutParameter{Decl: decl, ghost: ghost, addressable: addressable, context: context}
}

func (e *OutParameter) Rep() ast.PNode { return e.Decl }
func (e *OutParameter) Ghost() bool { return e.ghost }
func (e *OutParameter) Addressable() bool { return e.addressable }
func (e *OutParameter) Context() ExternalTypeInfo { return e.context }
func (e *OutParameter) String() string { return regularToString(e) }

// TypeSwitchVariable mirrors case class TypeSwitchVariable extends ActualVariable.
type TypeSwitchVariable struct {
	actualVariableMarker
	Decl *ast.PTypeSwitchStmt
	ghost bool
	addressable bool
	context ExternalTypeInfo
}

func NewTypeSwitchVariable(decl *ast.PTypeSwitchStmt, ghost bool, addressable bool, context ExternalTypeInfo) *TypeSwitchVariable {
	return &TypeSwitchVariable{Decl: decl, ghost: ghost, addressable: addressable, context: context}
}

func (e *TypeSwitchVariable) Rep() ast.PNode { return e.Decl }
func (e *TypeSwitchVariable) Ghost() bool { return e.ghost }
func (e *TypeSwitchVariable) Addressable() bool { return e.addressable }
func (e *TypeSwitchVariable) Context() ExternalTypeInfo { return e.context }
// String mirrors `decl.binder.fold("unknown")(_.toString)`.
func (e *TypeSwitchVariable) String() string {
	if !e.Decl.Binder.IsDefined() {
		return "unknown"
	}
	return e.Decl.Binder.Get().String()
}

// RangeVariable mirrors case class RangeVariable extends ActualVariable.
type RangeVariable struct {
	actualVariableMarker
	Idx int
	Exp *ast.PRange
	ghost bool
	addressable bool
	context ExternalTypeInfo
}

func NewRangeVariable(idx int, exp *ast.PRange, ghost bool, addressable bool, context ExternalTypeInfo) *RangeVariable {
	return &RangeVariable{Idx: idx, Exp: exp, ghost: ghost, addressable: addressable, context: context}
}

func (e *RangeVariable) Rep() ast.PNode { return e.Exp }
func (e *RangeVariable) Ghost() bool { return e.ghost }
func (e *RangeVariable) Addressable() bool { return e.addressable }
func (e *RangeVariable) Context() ExternalTypeInfo { return e.context }
func (e *RangeVariable) String() string { return regularToString(e) }

// RangeEnumerateVariable mirrors case class RangeEnumerateVariable extends ActualVariable.
type RangeEnumerateVariable struct {
	actualVariableMarker
	Exp *ast.PRange
	ghost bool
	context ExternalTypeInfo
}

func NewRangeEnumerateVariable(exp *ast.PRange, ghost bool, context ExternalTypeInfo) *RangeEnumerateVariable {
	return &RangeEnumerateVariable{Exp: exp, ghost: ghost, context: context}
}

func (e *RangeEnumerateVariable) Addressable() bool { return false }
func (e *RangeEnumerateVariable) Rep() ast.PNode { return e.Exp }
func (e *RangeEnumerateVariable) Ghost() bool { return e.ghost }
func (e *RangeEnumerateVariable) Context() ExternalTypeInfo { return e.context }
func (e *RangeEnumerateVariable) String() string { return regularToString(e) }

// NamedType mirrors case class NamedType extends ActualTypeEntity.
type NamedType struct {
	actualTypeEntityMarker
	Decl *ast.PTypeDef
	ghost bool
	context ExternalTypeInfo
}

func NewNamedType(decl *ast.PTypeDef, ghost bool, context ExternalTypeInfo) *NamedType {
	return &NamedType{Decl: decl, ghost: ghost, context: context}
}

func (e *NamedType) TypeDecl() ast.PTypeDecl { return e.Decl }
func (e *NamedType) Rep() ast.PNode { return e.Decl }
func (e *NamedType) Ghost() bool { return e.ghost }
func (e *NamedType) Context() ExternalTypeInfo { return e.context }
func (e *NamedType) String() string { return regularToString(e) }

// TypeAlias mirrors case class TypeAlias extends ActualTypeEntity.
type TypeAlias struct {
	actualTypeEntityMarker
	Decl *ast.PTypeAlias
	ghost bool
	context ExternalTypeInfo
}

func NewTypeAlias(decl *ast.PTypeAlias, ghost bool, context ExternalTypeInfo) *TypeAlias {
	return &TypeAlias{Decl: decl, ghost: ghost, context: context}
}

func (e *TypeAlias) TypeDecl() ast.PTypeDecl { return e.Decl }
func (e *TypeAlias) Rep() ast.PNode { return e.Decl }
func (e *TypeAlias) Ghost() bool { return e.ghost }
func (e *TypeAlias) Context() ExternalTypeInfo { return e.context }
func (e *TypeAlias) String() string { return regularToString(e) }

// Field mirrors case class Field extends ActualStructMember.
type Field struct {
	symbolAttributeMonitor
	actualStructMemberMarker
	Decl *ast.PFieldDecl
	ghost bool
	context ExternalTypeInfo
}

func NewField(decl *ast.PFieldDecl, ghost bool, context ExternalTypeInfo) *Field {
	return &Field{Decl: decl, ghost: ghost, context: context}
}

func (e *Field) Rep() ast.PNode { return e.Decl }
func (e *Field) Ghost() bool { return e.ghost }
func (e *Field) Context() ExternalTypeInfo { return e.context }
func (e *Field) String() string { return regularToString(e) }

// Embbed mirrors case class Embbed extends ActualStructMember.
type Embbed struct {
	symbolAttributeMonitor
	actualStructMemberMarker
	Decl *ast.PEmbeddedDecl
	ghost bool
	context ExternalTypeInfo
}

func NewEmbbed(decl *ast.PEmbeddedDecl, ghost bool, context ExternalTypeInfo) *Embbed {
	return &Embbed{Decl: decl, ghost: ghost, context: context}
}

func (e *Embbed) Rep() ast.PNode { return e.Decl }
func (e *Embbed) Ghost() bool { return e.ghost }
func (e *Embbed) Context() ExternalTypeInfo { return e.context }
func (e *Embbed) String() string { return regularToString(e) }

// MethodImpl mirrors case class MethodImpl extends Method.
type MethodImpl struct {
    sourceSignature *sourceCallableSignature
	symbolAttributeMonitor
	methodMarker
	Decl *ast.PMethodDecl
	ghost bool
	context ExternalTypeInfo
}

func NewMethodImpl(decl *ast.PMethodDecl, ghost bool, context ExternalTypeInfo) *MethodImpl {
	return &MethodImpl{Decl: decl, ghost: ghost, context: context}
}

func (e *MethodImpl) Rep() ast.PNode { return e.Decl }
func (e *MethodImpl) IsPure() bool { return e.Decl.Spec.IsPure }
func (e *MethodImpl) Args() []ast.PParameter {
    if e.sourceSignature!=nil{return e.ScopedSourceArgsVector().Values()}
    return e.Decl.Args.Values()
}
func (e *MethodImpl) Result() *ast.PResult {
    if e.sourceSignature!=nil{return e.sourceSignature.bound(e,e.Decl).result}
    return e.Decl.Result
}
func (e *MethodImpl) IsAtomic() bool {
    if e.sourceSignature!=nil{return e.sourceSignature.bound(e,e.Decl).atomic}
    return e.Decl.Spec.IsAtomic
}
func (e *MethodImpl) IsOpaque() bool { return e.Decl.Spec.IsOpaque }
func (e *MethodImpl) Ghost() bool { return e.ghost }
func (e *MethodImpl) Context() ExternalTypeInfo { return e.context }
func (e *MethodImpl) String() string { return regularToString(e) }

// MethodSpec mirrors case class MethodSpec extends Method.
type MethodSpec struct {
    sourceSignature *sourceCallableSignature
	symbolAttributeMonitor
	methodMarker
	Spec *ast.PMethodSig
	ItfDef *ast.PInterfaceType
	ghost bool
	context ExternalTypeInfo
	itfOnce sync.Once
	itf *InterfaceT
}

func NewMethodSpec(spec *ast.PMethodSig, itfDef *ast.PInterfaceType, ghost bool, context ExternalTypeInfo) *MethodSpec {
	return &MethodSpec{Spec: spec, ItfDef: itfDef, ghost: ghost, context: context}
}

func (e *MethodSpec) Rep() ast.PNode { return e.Spec }
func (e *MethodSpec) IsPure() bool { return e.Spec.Spec.IsPure }
func (e *MethodSpec) Args() []ast.PParameter {
    if e.sourceSignature!=nil{return e.ScopedSourceArgsVector().Values()}
    return e.Spec.Args.Values()
}
func (e *MethodSpec) Result() *ast.PResult { return e.Spec.Result }
func (e *MethodSpec) IsAtomic() bool {
    if e.sourceSignature!=nil{return e.sourceSignature.bound(e,e.Spec).atomic}
    return e.Spec.Spec.IsAtomic
}
func (e *MethodSpec) Ghost() bool { return e.ghost }
func (e *MethodSpec) Context() ExternalTypeInfo { return e.context }
func (e *MethodSpec) String() string { return regularToString(e) }
// ItfType mirrors the lazy val: context.interfaceSymbType(itfDef), memoized on demand.
func (e *MethodSpec) ItfType() *InterfaceT {
	e.itfOnce.Do(func() { e.itf = e.context.InterfaceSymbType(e.ItfDef) })
	return e.itf
}

// Import mirrors case class Import extends ActualRegular with TypeEntity.
type Import struct {
	actualRegularMarker
	typeEntityMarker
	Decl ast.PImport
	context ExternalTypeInfo
}

func NewImport(decl ast.PImport, context ExternalTypeInfo) *Import {
	return &Import{Decl: decl, context: context}
}

func (e *Import) Rep() ast.PNode { return e.Decl }
func (e *Import) Ghost() bool { return false }
func (*Import) IsError() bool { return false }
func (*Import) isRegular() {}
func (e *Import) Context() ExternalTypeInfo { return e.context }
func (e *Import) String() string { return regularToString(e) }

// FPredicate mirrors case class FPredicate extends Predicate.
type FPredicate struct {
    sourceSignature *sourceCallableSignature
	predicateMarker
	Decl *ast.PFPredicateDecl
	context ExternalTypeInfo
}

func NewFPredicate(decl *ast.PFPredicateDecl, context ExternalTypeInfo) *FPredicate {
	return &FPredicate{Decl: decl, context: context}
}

func (e *FPredicate) Rep() ast.PNode { return e.Decl }
func (e *FPredicate) Args() []ast.PParameter {
    if e.sourceSignature!=nil{return e.ScopedSourceArgsVector().Values()}
    return e.Decl.Args.Values()
}
func (e *FPredicate) Context() ExternalTypeInfo { return e.context }
func (e *FPredicate) String() string { return regularToString(e) }

// ClosureSpec mirrors case class ClosureSpec extends GhostDataEntity with ClosureSpecTarget.
type ClosureSpec struct {
    sourceSignature *sourceCallableSignature
	ghostDataEntityMarker
	closureSpecTargetMarker
	Decl *ast.PClosureSpecDecl
	context ExternalTypeInfo
}

func NewClosureSpec(decl *ast.PClosureSpecDecl, context ExternalTypeInfo) *ClosureSpec {
	return &ClosureSpec{Decl: decl, context: context}
}

func (e *ClosureSpec) Rep() ast.PNode { return e.Decl }
func (e *ClosureSpec) Args() []ast.PParameter {
    if e.sourceSignature!=nil{return e.ScopedSourceArgsVector().Values()}
    return e.Decl.Args.Values()
}
func (e *ClosureSpec) Result() *ast.PResult {
    if e.sourceSignature!=nil{return e.sourceSignature.bound(e,e.Decl).result}
    return e.Decl.Result
}
func (e *ClosureSpec) Spec() *ast.PFunctionSpec { return e.Decl.Spec }
func (e *ClosureSpec) SpecifiesGhostClosures() bool { return e.Decl.IsGhost }
func (e *ClosureSpec) IsPure() bool { return e.Spec().IsPure }
func (e *ClosureSpec) Context() ExternalTypeInfo { return e.context }
func (e *ClosureSpec) String() string { return regularToString(e) }

// BoundVariable mirrors case class BoundVariable extends GhostVariable.
type BoundVariable struct {
	ghostVariableMarker
	Decl *ast.PBoundVariable
	context ExternalTypeInfo
}

func NewBoundVariable(decl *ast.PBoundVariable, context ExternalTypeInfo) *BoundVariable {
	return &BoundVariable{Decl: decl, context: context}
}

func (e *BoundVariable) Rep() ast.PNode { return e.Decl }
func (e *BoundVariable) Addressable() bool { return false }
func (e *BoundVariable) Context() ExternalTypeInfo { return e.context }
func (e *BoundVariable) String() string { return regularToString(e) }

// MPredicateImpl mirrors case class MPredicateImpl extends MPredicate.
type MPredicateImpl struct {
    sourceSignature *sourceCallableSignature
	symbolAttributeMonitor
	mPredicateMarker
	Decl *ast.PMPredicateDecl
	context ExternalTypeInfo
}

func NewMPredicateImpl(decl *ast.PMPredicateDecl, context ExternalTypeInfo) *MPredicateImpl {
	return &MPredicateImpl{Decl: decl, context: context}
}

func (e *MPredicateImpl) Rep() ast.PNode { return e.Decl }
func (e *MPredicateImpl) Args() []ast.PParameter {
    if e.sourceSignature!=nil{return e.ScopedSourceArgsVector().Values()}
    return e.Decl.Args.Values()
}
func (e *MPredicateImpl) Context() ExternalTypeInfo { return e.context }
func (e *MPredicateImpl) String() string { return regularToString(e) }

// MPredicateSpec mirrors case class MPredicateSpec extends MPredicate.
type MPredicateSpec struct {
    sourceSignature *sourceCallableSignature
	symbolAttributeMonitor
	mPredicateMarker
	Decl *ast.PMPredicateSig
	ItfDef *ast.PInterfaceType
	context ExternalTypeInfo
	itfOnce sync.Once
	itf *InterfaceT
}

func NewMPredicateSpec(decl *ast.PMPredicateSig, itfDef *ast.PInterfaceType, context ExternalTypeInfo) *MPredicateSpec {
	return &MPredicateSpec{Decl: decl, ItfDef: itfDef, context: context}
}

func (e *MPredicateSpec) Rep() ast.PNode { return e.Decl }
func (e *MPredicateSpec) Args() []ast.PParameter {
    if e.sourceSignature!=nil{return e.ScopedSourceArgsVector().Values()}
    return e.Decl.Args.Values()
}
func (e *MPredicateSpec) Context() ExternalTypeInfo { return e.context }
func (e *MPredicateSpec) String() string { return regularToString(e) }
// ItfType mirrors the lazy val: context.interfaceSymbType(itfDef), memoized on demand.
func (e *MPredicateSpec) ItfType() *InterfaceT {
	e.itfOnce.Do(func() { e.itf = e.context.InterfaceSymbType(e.ItfDef) })
	return e.itf
}

// DomainFunction mirrors case class DomainFunction extends GhostTypeMember with WithArguments with WithResult.
type DomainFunction struct {
    sourceSignature *sourceCallableSignature
	symbolAttributeMonitor
	ghostTypeMemberMarker
	withArgumentsMarker
	withResultMarker
	Decl *ast.PDomainFunction
	Domain *ast.PDomainType
	context ExternalTypeInfo
}

func NewDomainFunction(decl *ast.PDomainFunction, domain *ast.PDomainType, context ExternalTypeInfo) *DomainFunction {
	return &DomainFunction{Decl: decl, Domain: domain, context: context}
}

func (e *DomainFunction) Rep() ast.PNode { return e.Decl }
func (e *DomainFunction) Args() []ast.PParameter {
    if e.sourceSignature!=nil{return e.ScopedSourceArgsVector().Values()}
    return e.Decl.Args.Values()
}
func (e *DomainFunction) Result() *ast.PResult {
    if e.sourceSignature!=nil{return e.sourceSignature.bound(e,e.Decl).result}
    return e.Decl.Result
}
func (e *DomainFunction) Context() ExternalTypeInfo { return e.context }
func (e *DomainFunction) String() string { return regularToString(e) }

// MatchVariable mirrors case class MatchVariable extends GhostVariable.
type MatchVariable struct {
	ghostVariableMarker
	Decl *ast.PMatchBindVar
	P ast.PNode
	context ExternalTypeInfo
}

func NewMatchVariable(decl *ast.PMatchBindVar, p ast.PNode, context ExternalTypeInfo) *MatchVariable {
	return &MatchVariable{Decl: decl, P: p, context: context}
}

func (e *MatchVariable) Rep() ast.PNode { return e.Decl }
func (e *MatchVariable) Addressable() bool { return false }
func (e *MatchVariable) Context() ExternalTypeInfo { return e.context }
func (e *MatchVariable) String() string { return regularToString(e) }

// AdtClause mirrors case class AdtClause extends GhostTypeMember with TypeEntity.
type AdtClause struct {
	symbolAttributeMonitor
	ghostTypeMemberMarker
	typeEntityMarker
	Decl *ast.PAdtClause
	TypeDecl *ast.PTypeDef
	AdtDecl *ast.PAdtType
	fields ast.SourceFieldDeclsVector
	context ExternalTypeInfo
}

func NewAdtClause(decl *ast.PAdtClause, typeDecl *ast.PTypeDef, context ExternalTypeInfo) *AdtClause {
	// Scala requires typeDecl.right.isInstanceOf[PAdtType].
	adt, ok := typeDecl.Right.(*ast.PAdtType)
	if !ok {
		panic("require failed: typeDecl.right.isInstanceOf[PAdtType]")
	}
	var fields []*ast.PFieldDecl
	for _, f := range decl.Args.Values() {
		fields = append(fields, f.Fields.Values()...)
	}
	return &AdtClause{Decl: decl, TypeDecl: typeDecl, AdtDecl: adt, fields: ast.NewSourceFieldDeclsVectorFromBuilderResult(fields), context: context}
}

func (e *AdtClause) Rep() ast.PNode { return e.Decl }
func (e *AdtClause) GetName() string { return e.Decl.Id.Name }
func (e *AdtClause) Fields() []*ast.PFieldDecl { return e.fields.Values() }
func (e *AdtClause) Context() ExternalTypeInfo { return e.context }
func (e *AdtClause) String() string { return regularToString(e) }

// AdtDestructor mirrors case class AdtDestructor extends AdtMember.
type AdtDestructor struct {
	symbolAttributeMonitor
	adtMemberMarker
	Decl *ast.PFieldDecl
	TypeDecl *ast.PTypeDef
	AdtType *ast.PAdtType
	context ExternalTypeInfo
}

func NewAdtDestructor(decl *ast.PFieldDecl, typeDecl *ast.PTypeDef, adtType *ast.PAdtType, context ExternalTypeInfo) *AdtDestructor {
	return &AdtDestructor{Decl: decl, TypeDecl: typeDecl, AdtType: adtType, context: context}
}

func (e *AdtDestructor) Rep() ast.PNode { return e.Decl }
func (e *AdtDestructor) GetName() string { return e.Decl.Id.Name }
func (e *AdtDestructor) Context() ExternalTypeInfo { return e.context }
func (e *AdtDestructor) String() string { return regularToString(e) }

// AdtDiscriminator mirrors case class AdtDiscriminator extends AdtMember.
type AdtDiscriminator struct {
	symbolAttributeMonitor
	adtMemberMarker
	Decl *ast.PAdtClause
	TypeDecl *ast.PTypeDef
	AdtType *ast.PAdtType
	context ExternalTypeInfo
}

func NewAdtDiscriminator(decl *ast.PAdtClause, typeDecl *ast.PTypeDef, adtType *ast.PAdtType, context ExternalTypeInfo) *AdtDiscriminator {
	return &AdtDiscriminator{Decl: decl, TypeDecl: typeDecl, AdtType: adtType, context: context}
}

func (e *AdtDiscriminator) Rep() ast.PNode { return e.Decl }
func (e *AdtDiscriminator) GetName() string { return "is" + e.Decl.Id.Name }
func (e *AdtDiscriminator) Context() ExternalTypeInfo { return e.context }
func (e *AdtDiscriminator) String() string { return regularToString(e) }

// BuiltInFunction mirrors case class BuiltInFunction extends BuiltInActualEntity.
type BuiltInFunction struct {
	builtInActualEntityMarker
	tag BuiltInFunctionTag
	rep ast.PNode
	context ExternalTypeInfo
}

func NewBuiltInFunction(tag BuiltInFunctionTag, rep ast.PNode, context ExternalTypeInfo) *BuiltInFunction {
	return &BuiltInFunction{tag: tag, rep: rep, context: context}
}

func (e *BuiltInFunction) Tag() BuiltInMemberTag { return e.tag }
func (e *BuiltInFunction) Rep() ast.PNode { return e.rep }
func (e *BuiltInFunction) Ghost() bool { return e.tag.Ghost() }
func (e *BuiltInFunction) Context() ExternalTypeInfo { return e.context }
func (e *BuiltInFunction) IsPure() bool { return e.tag.IsPure() }
func (e *BuiltInFunction) String() string { return regularToString(e) }

// BuiltInMethod mirrors case class BuiltInMethod extends BuiltInActualEntity with BuiltInMethodLike with ActualTypeMember.
type BuiltInMethod struct {
	symbolAttributeMonitor
	builtInActualEntityMarker
	builtInMethodLikeMarker
	actualTypeMemberMarker
	tag BuiltInMethodTag
	rep ast.PNode
	context ExternalTypeInfo
}

func NewBuiltInMethod(tag BuiltInMethodTag, rep ast.PNode, context ExternalTypeInfo) *BuiltInMethod {
	return &BuiltInMethod{tag: tag, rep: rep, context: context}
}

func (e *BuiltInMethod) Tag() BuiltInMemberTag { return e.tag }
func (e *BuiltInMethod) Rep() ast.PNode { return e.rep }
func (e *BuiltInMethod) Ghost() bool { return e.tag.Ghost() }
func (e *BuiltInMethod) Context() ExternalTypeInfo { return e.context }
func (e *BuiltInMethod) IsPure() bool { return e.tag.IsPure() }
func (e *BuiltInMethod) String() string { return regularToString(e) }

// BuiltInFPredicate mirrors case class BuiltInFPredicate extends BuiltInPredicate.
type BuiltInFPredicate struct {
	builtInPredicateMarker
	tag BuiltInFPredicateTag
	rep ast.PNode
	context ExternalTypeInfo
}

func NewBuiltInFPredicate(tag BuiltInFPredicateTag, rep ast.PNode, context ExternalTypeInfo) *BuiltInFPredicate {
	return &BuiltInFPredicate{tag: tag, rep: rep, context: context}
}

func (e *BuiltInFPredicate) Tag() BuiltInMemberTag { return e.tag }
func (e *BuiltInFPredicate) Rep() ast.PNode { return e.rep }
func (e *BuiltInFPredicate) Context() ExternalTypeInfo { return e.context }
func (e *BuiltInFPredicate) String() string { return regularToString(e) }

// BuiltInMPredicate mirrors case class BuiltInMPredicate extends BuiltInPredicate with BuiltInMethodLike with GhostTypeMember.
type BuiltInMPredicate struct {
	symbolAttributeMonitor
	builtInPredicateMarker
	builtInMethodLikeMarker
	ghostTypeMemberMarker
	tag BuiltInMPredicateTag
	rep ast.PNode
	context ExternalTypeInfo
}

func NewBuiltInMPredicate(tag BuiltInMPredicateTag, rep ast.PNode, context ExternalTypeInfo) *BuiltInMPredicate {
	return &BuiltInMPredicate{tag: tag, rep: rep, context: context}
}

func (e *BuiltInMPredicate) Tag() BuiltInMemberTag { return e.tag }
func (e *BuiltInMPredicate) Rep() ast.PNode { return e.rep }
func (e *BuiltInMPredicate) Context() ExternalTypeInfo { return e.context }
func (e *BuiltInMPredicate) String() string { return regularToString(e) }

// BuiltInType mirrors case class BuiltInType extends BuiltInActualEntity with TypeEntity.
type BuiltInType struct {
	builtInActualEntityMarker
	typeEntityMarker
	tag BuiltInTypeTag
	rep ast.PNode
	context ExternalTypeInfo
}

func NewBuiltInType(tag BuiltInTypeTag, rep ast.PNode, context ExternalTypeInfo) *BuiltInType {
	return &BuiltInType{tag: tag, rep: rep, context: context}
}

func (e *BuiltInType) Tag() BuiltInMemberTag { return e.tag }
func (e *BuiltInType) Rep() ast.PNode { return e.rep }
func (e *BuiltInType) Ghost() bool { return e.tag.Ghost() }
func (e *BuiltInType) Context() ExternalTypeInfo { return e.context }
func (e *BuiltInType) String() string { return regularToString(e) }

// Label mirrors case class Label(decl, ghost) extends Entity with Product.
type Label struct {
	entityBase
	Decl  *ast.PLabeledStmt
	Ghost bool
}

func NewLabel(decl *ast.PLabeledStmt, ghost bool) *Label { return &Label{Decl: decl, Ghost: ghost} }

// WandLhsLabel mirrors case object WandLhsLabel extends Entity.
type WandLhsLabel struct{ entityBase }

// WandLhsLabelSingleton is the one instance of the case object.
var WandLhsLabelSingleton = &WandLhsLabel{}

// SymbolEnvironment is `object SymbolTable extends Environments[Entity]`: the single
// environment library all name resolution shares, including its name counter.
var SymbolEnvironment = sourcebase.NewEnvironments[Entity]()

// Explicit forwarders for diamond-embedded markers: Go reports ambiguous selectors for
// IsError/isRegular reached through two same-depth paths, so each composite states them
// once. Scala resolves the same way: Regular supplies isError = false (SymbolTable.scala).
func (actualDataEntityMarker) IsError() bool { return false }
func (actualDataEntityMarker) isRegular() {}
func (closureSpecTargetMarker) IsError() bool { return false }
func (closureSpecTargetMarker) isRegular() {}
func (actualConstantMarker) IsError() bool { return false }
func (actualConstantMarker) isRegular() {}
func (actualVariableMarker) IsError() bool { return false }
func (actualVariableMarker) isRegular() {}
func (actualTypeEntityMarker) IsError() bool { return false }
func (actualTypeEntityMarker) isRegular() {}
func (actualTypeMemberMarker) IsError() bool { return false }
func (actualTypeMemberMarker) isRegular() {}
func (actualStructMemberMarker) IsError() bool { return false }
func (actualStructMemberMarker) isRegular() {}
func (methodLikeMarker) IsError() bool { return false }
func (methodLikeMarker) isRegular() {}
func (methodMarker) IsError() bool { return false }
func (methodMarker) isRegular() {}
func (ghostDataEntityMarker) IsError() bool { return false }
func (ghostDataEntityMarker) isRegular() {}
func (predicateMarker) IsError() bool { return false }
func (predicateMarker) isRegular() {}
func (ghostConstantMarker) IsError() bool { return false }
func (ghostConstantMarker) isRegular() {}
func (ghostVariableMarker) IsError() bool { return false }
func (ghostVariableMarker) isRegular() {}
func (ghostTypeMemberMarker) IsError() bool { return false }
func (ghostTypeMemberMarker) isRegular() {}
func (mPredicateMarker) IsError() bool { return false }
func (mPredicateMarker) isRegular() {}
func (ghostStructMemberMarker) IsError() bool { return false }
func (ghostStructMemberMarker) isRegular() {}
func (builtInActualEntityMarker) IsError() bool { return false }
func (builtInActualEntityMarker) isRegular() {}
func (builtInMethodLikeMarker) IsError() bool { return false }
func (builtInMethodLikeMarker) isRegular() {}
func (builtInPredicateMarker) IsError() bool { return false }
func (builtInPredicateMarker) isRegular() {}


// Concrete ghost entities resolve the equal-depth diamonds inherited from
// their constituent markers. They remain ordinary Regular entities; Ghost
// is the inherited GhostRegular declaration, independent of closure/tag data.
func (*ClosureSpec) IsError() bool { return false }
func (*ClosureSpec) isRegular() {}
func (*ClosureSpec) isDataEntity() {}
// The named function literal combines two equal-depth data-entity markers.
func (*Closure) IsError() bool { return false }
func (*Closure) isRegular() {}
func (*Closure) isDataEntity() {}
// The concrete closure proof parameters have ActualVariable's two DataEntity paths.
func (*InParameter) isDataEntity() {}
func (*OutParameter) isDataEntity() {}
// The remaining concrete ActualVariable entities have the same two DataEntity paths.
func (*SingleLocalVariable) isDataEntity() {}
func (*MultiLocalVariable) isDataEntity() {}
func (*GlobalVariable) isDataEntity() {}
func (*ReceiverParameter) isDataEntity() {}
func (*TypeSwitchVariable) isDataEntity() {}
func (*RangeVariable) isDataEntity() {}
func (*RangeEnumerateVariable) isDataEntity() {}
// ActualStructMember and Method combine equal-depth TypeMember paths.
func (*Field) isTypeMember() {}
func (*Embbed) isTypeMember() {}
func (*MethodImpl) isTypeMember() {}
func (*MethodSpec) isTypeMember() {}
// MPredicate inherits both MethodLike and GhostTypeMember, plus Predicate.
func (*MPredicateImpl) isTypeMember() {}
func (*MPredicateImpl) isWithArguments() {}
func (*MPredicateSpec) isTypeMember() {}
func (*MPredicateSpec) isWithArguments() {}
// BuiltInMethod extends all three concrete member traits in Scala.
func (*BuiltInMethod) IsError() bool { return false }
func (*BuiltInMethod) isRegular() {}
func (*BuiltInMethod) isBuiltInEntity() {}
func (*BuiltInMethod) isActualRegular() {}
func (*BuiltInMethod) isTypeMember() {}
func (*BuiltInMPredicate) IsError() bool { return false }
func (*BuiltInMPredicate) isRegular() {}
func (*BuiltInMPredicate) isBuiltInEntity() {}
func (*BuiltInMPredicate) isTypeMember() {}
func (*BuiltInMPredicate) Ghost() bool { return true }
func (*BuiltInMPredicate) isGhostRegular() {}
