// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/dependencyAnalysis/DependencyType.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// OriginTypeObjT is the object OriginType.
type OriginTypeObjT struct{ _ byte; sourceOrigin *sourceOriginTypeModule; sourceOriginNativeAccessed bool }

var OriginTypeObj = &OriginTypeObjT{}

// OriginType is the trait OriginType.OriginType.
type OriginType interface {
	Is_OriginType()
	AsDepType() *DependencyType
}

// OriginTypeBase holds the behaviour shared by all origin types.
type OriginTypeBase struct{ rt.SelfHolder }

func (*OriginTypeBase) Is_OriginType() {}

// AsDepType is OriginType.asDepType().
func (b *OriginTypeBase) AsDepType() *DependencyType {
	return DependencyTypeObj.Apply(b.Self().(OriginType))
}

type ExplicitAssumptionType interface {
	OriginType
	Is_ExplicitAssumptionType()
}

type PostconditionType interface {
	OriginType
	Is_PostconditionType()
}

type PreconditionType interface {
	OriginType
	Is_PreconditionType()
}

type ExplicitAssertionType interface {
	OriginType
	Is_ExplicitAssertionType()
}

type InternalType interface {
	OriginType
	Is_InternalType()
}

type ImportedType interface {
	OriginType
	Is_ImportedType()
}

type VerificationAnnotationType interface {
	OriginType
	Is_VerificationAnnotationType()
}

type SourceCodeType interface {
	OriginType
	Is_SourceCodeType()
}

// ExplicitT is the case object Explicit.
type ExplicitT struct {
	OriginTypeBase
	_ byte
}

var Explicit = newExplicitT()

func newExplicitT() *ExplicitT {
	x := &ExplicitT{}
	x.InitSelf(x)
	return x
}

func (*ExplicitT) Is_ExplicitAssumptionType()     {}
func (*ExplicitT) Is_ExplicitAssertionType()      {}
func (*ExplicitT) Is_VerificationAnnotationType() {}
func (*ExplicitT) ProductPrefix() string          { return "Explicit" }
func (*ExplicitT) ProductElements() []any         { return nil }

// PathConditionT is the case object PathCondition.
type PathConditionT struct {
	OriginTypeBase
	_ byte
}

var PathCondition = newPathConditionT()

func newPathConditionT() *PathConditionT {
	x := &PathConditionT{}
	x.InitSelf(x)
	return x
}

func (*PathConditionT) Is_SourceCodeType()     {}
func (*PathConditionT) ProductPrefix() string  { return "PathCondition" }
func (*PathConditionT) ProductElements() []any { return nil }

// SourceCodeT is the case object SourceCode.
type SourceCodeT struct {
	OriginTypeBase
	_ byte
}

var SourceCode = newSourceCodeT()

func newSourceCodeT() *SourceCodeT {
	x := &SourceCodeT{}
	x.InitSelf(x)
	return x
}

func (*SourceCodeT) Is_SourceCodeType()     {}
func (*SourceCodeT) ProductPrefix() string  { return "SourceCode" }
func (*SourceCodeT) ProductElements() []any { return nil }

// OriginType_MethodCallObjT is the case object MethodCall of OriginType.
type OriginType_MethodCallObjT struct {
	OriginTypeBase
	_ byte
}

var OriginType_MethodCallObj = newOriginType_MethodCallObjT()

func newOriginType_MethodCallObjT() *OriginType_MethodCallObjT {
	x := &OriginType_MethodCallObjT{}
	x.InitSelf(x)
	return x
}

func (*OriginType_MethodCallObjT) Is_SourceCodeType()     {}
func (*OriginType_MethodCallObjT) ProductPrefix() string  { return "MethodCall" }
func (*OriginType_MethodCallObjT) ProductElements() []any { return nil }

// GhostT is the case object Ghost.
type GhostT struct {
	OriginTypeBase
	_ byte
}

var Ghost = newGhostT()

func newGhostT() *GhostT {
	x := &GhostT{}
	x.InitSelf(x)
	return x
}

func (*GhostT) Is_SourceCodeType()     {}
func (*GhostT) ProductPrefix() string  { return "Ghost" }
func (*GhostT) ProductElements() []any { return nil }

// UnknownT is the case object Unknown.
type UnknownT struct {
	OriginTypeBase
	_ byte
}

var Unknown = newUnknownT()

func newUnknownT() *UnknownT {
	x := &UnknownT{}
	x.InitSelf(x)
	return x
}

func (*UnknownT) Is_SourceCodeType()     {}
func (*UnknownT) ProductPrefix() string  { return "Unknown" }
func (*UnknownT) ProductElements() []any { return nil }

// LoopInvariantT is the case object LoopInvariant.
type LoopInvariantT struct {
	OriginTypeBase
	_ byte
}

var LoopInvariant = newLoopInvariantT()

func newLoopInvariantT() *LoopInvariantT {
	x := &LoopInvariantT{}
	x.InitSelf(x)
	return x
}

func (*LoopInvariantT) Is_VerificationAnnotationType() {}
func (*LoopInvariantT) ProductPrefix() string          { return "LoopInvariant" }
func (*LoopInvariantT) ProductElements() []any         { return nil }

// DomainAxiomObjT is the case object DomainAxiom.
type DomainAxiomObjT struct {
	OriginTypeBase
	_ byte
}

var DomainAxiomObj = newDomainAxiomObjT()

func newDomainAxiomObjT() *DomainAxiomObjT {
	x := &DomainAxiomObjT{}
	x.InitSelf(x)
	return x
}

func (*DomainAxiomObjT) Is_VerificationAnnotationType() {}
func (*DomainAxiomObjT) ProductPrefix() string          { return "DomainAxiom" }
func (*DomainAxiomObjT) ProductElements() []any         { return nil }

// RewriteT is the case object Rewrite.
type RewriteT struct {
	OriginTypeBase
	_ byte
}

var Rewrite = newRewriteT()

func newRewriteT() *RewriteT {
	x := &RewriteT{}
	x.InitSelf(x)
	return x
}

func (*RewriteT) Is_VerificationAnnotationType() {}
func (*RewriteT) ProductPrefix() string          { return "Rewrite" }
func (*RewriteT) ProductElements() []any         { return nil }

// FunctionBodyT is the case object FunctionBody.
type FunctionBodyT struct {
	OriginTypeBase
	_ byte
}

var FunctionBody = newFunctionBodyT()

func newFunctionBodyT() *FunctionBodyT {
	x := &FunctionBodyT{}
	x.InitSelf(x)
	return x
}

func (*FunctionBodyT) Is_VerificationAnnotationType() {}
func (*FunctionBodyT) ProductPrefix() string          { return "FunctionBody" }
func (*FunctionBodyT) ProductElements() []any         { return nil }

// AnnotationT is the case object Annotation.
type AnnotationT struct {
	OriginTypeBase
	_ byte
}

var Annotation = newAnnotationT()

func newAnnotationT() *AnnotationT {
	x := &AnnotationT{}
	x.InitSelf(x)
	return x
}

func (*AnnotationT) Is_VerificationAnnotationType() {}
func (*AnnotationT) ProductPrefix() string          { return "Annotation" }
func (*AnnotationT) ProductElements() []any         { return nil }

// PreconditionT is the case object Precondition.
type PreconditionT struct {
	OriginTypeBase
	_ byte
}

var Precondition = newPreconditionT()

func newPreconditionT() *PreconditionT {
	x := &PreconditionT{}
	x.InitSelf(x)
	return x
}

func (*PreconditionT) Is_PreconditionType()           {}
func (*PreconditionT) Is_VerificationAnnotationType() {}
func (*PreconditionT) ProductPrefix() string          { return "Precondition" }
func (*PreconditionT) ProductElements() []any         { return nil }

// ExplicitPostconditionT is the case object ExplicitPostcondition.
type ExplicitPostconditionT struct {
	OriginTypeBase
	_ byte
}

var ExplicitPostcondition = newExplicitPostconditionT()

func newExplicitPostconditionT() *ExplicitPostconditionT {
	x := &ExplicitPostconditionT{}
	x.InitSelf(x)
	return x
}

func (*ExplicitPostconditionT) Is_ExplicitAssumptionType()     {}
func (*ExplicitPostconditionT) Is_PostconditionType()          {}
func (*ExplicitPostconditionT) Is_ExplicitAssertionType()      {}
func (*ExplicitPostconditionT) Is_VerificationAnnotationType() {}
func (*ExplicitPostconditionT) ProductPrefix() string          { return "ExplicitPostcondition" }
func (*ExplicitPostconditionT) ProductElements() []any         { return nil }

// ImplicitPostconditionT is the case object ImplicitPostcondition.
type ImplicitPostconditionT struct {
	OriginTypeBase
	_ byte
}

var ImplicitPostcondition = newImplicitPostconditionT()

func newImplicitPostconditionT() *ImplicitPostconditionT {
	x := &ImplicitPostconditionT{}
	x.InitSelf(x)
	return x
}

func (*ImplicitPostconditionT) Is_PostconditionType()          {}
func (*ImplicitPostconditionT) Is_ExplicitAssertionType()      {}
func (*ImplicitPostconditionT) Is_VerificationAnnotationType() {}
func (*ImplicitPostconditionT) ProductPrefix() string          { return "ImplicitPostcondition" }
func (*ImplicitPostconditionT) ProductElements() []any         { return nil }

// ImportedT is the case object Imported.
type ImportedT struct {
	OriginTypeBase
	_ byte
}

var Imported = newImportedT()

func newImportedT() *ImportedT {
	x := &ImportedT{}
	x.InitSelf(x)
	return x
}

func (*ImportedT) Is_ImportedType()               {}
func (*ImportedT) Is_VerificationAnnotationType() {}
func (*ImportedT) ProductPrefix() string          { return "Imported" }
func (*ImportedT) ProductElements() []any         { return nil }

// InternalObjT is the case object Internal.
type InternalObjT struct {
	OriginTypeBase
	_ byte
}

var InternalObj = newInternalObjT()

func newInternalObjT() *InternalObjT {
	x := &InternalObjT{}
	x.InitSelf(x)
	return x
}

func (*InternalObjT) Is_InternalType()       {}
func (*InternalObjT) ProductPrefix() string  { return "Internal" }
func (*InternalObjT) ProductElements() []any { return nil }

// TriggerObjT is the case object Trigger.
type TriggerObjT struct {
	OriginTypeBase
	_ byte
}

var TriggerObj = newTriggerObjT()

func newTriggerObjT() *TriggerObjT {
	x := &TriggerObjT{}
	x.InitSelf(x)
	return x
}

func (*TriggerObjT) Is_InternalType()       {}
func (*TriggerObjT) ProductPrefix() string  { return "Trigger" }
func (*TriggerObjT) ProductElements() []any { return nil }

var originTypeValues = rt.SetOf[OriginType](
	Explicit,
	LoopInvariant,
	PathCondition,
	Rewrite,
	SourceCode,
	DomainAxiomObj,
	InternalObj,
	TriggerObj,
	ExplicitPostcondition,
	ImplicitPostcondition,
	Imported,
	OriginType_MethodCallObj,
	FunctionBody,
	Precondition,
	Ghost,
	Annotation,
	Unknown,
)

// Values returns the values set of OriginType.
func (o *OriginTypeObjT) Values() rt.Set[OriginType] { o.requireOrdinaryOriginValues(); return originTypeValues }

// FromString returns the origin type whose toString equals s.
func (o *OriginTypeObjT) FromString(s string) rt.Option[OriginType] {
    o.requireOrdinaryOriginValues()
	return originTypeValues.Find(func(v OriginType) bool { return rt.Str(v) == s })
}

// Internal and Trigger retain object-qualified access to the same Scala case objects.
func (o *OriginTypeObjT) Internal() *InternalObjT { o.requireOrdinaryOriginValues(); return InternalObj }
func (o *OriginTypeObjT) Trigger() *TriggerObjT { o.requireOrdinaryOriginValues(); return TriggerObj }

// GetPostcondTypeDefault2 and GetPostcondTypeDefault3 are Scala's default arguments.
func (o *OriginTypeObjT) GetPostcondTypeDefault2() rt.Option[*DependencyType] { o.requireOrdinaryOriginValues(); return rt.None[*DependencyType]() }
func (o *OriginTypeObjT) GetPostcondTypeDefault3() bool { o.requireOrdinaryOriginValues(); return false }

// GetPostcondType is OriginType.getPostcondType.
func (o *OriginTypeObjT) GetPostcondType(isAbstractFunction bool, dependencyType rt.Option[*DependencyType], isImported bool) OriginType {
    o.requireOrdinaryOriginValues()
	if isImported {
		return Imported
	}
	if dt, ok := dependencyType.Unpack(); ok {
		switch dt.AssertionType().(type) {
		case *ExplicitT, *ExplicitPostconditionT:
			return ExplicitPostcondition
		case *ImportedT:
			return Imported
		case *ImplicitPostconditionT:
			return ImplicitPostcondition
		case *InternalObjT:
			return InternalObj
		case *AnnotationT, *GhostT:
			return OriginTypeObj.getPostcondTypeDefault(isAbstractFunction)
		default:
			return OriginTypeObj.getPostcondTypeDefault(isAbstractFunction)
		}
	}
	return OriginTypeObj.getPostcondTypeDefault(isAbstractFunction)
}

func (*OriginTypeObjT) getPostcondTypeDefault(isAbstractFunction bool) OriginType {
	if isAbstractFunction {
		return ExplicitPostcondition
	}
	return ImplicitPostcondition
}

// DependencyTypeObjT is the object DependencyType.
type DependencyTypeObjT struct{ _ byte }

var DependencyTypeObj = &DependencyTypeObjT{}

var explicitAssertionDependencyType = NewDependencyType(InternalObj, Explicit)
var explicitAssumptionDependencyType = NewDependencyType(Explicit, Annotation)

// ExplicitAssertion is DependencyType.ExplicitAssertion.
func (*DependencyTypeObjT) ExplicitAssertion() *DependencyType {
	return explicitAssertionDependencyType
}

// ExplicitAssumption is DependencyType.ExplicitAssumption.
func (*DependencyTypeObjT) ExplicitAssumption() *DependencyType {
	return explicitAssumptionDependencyType
}

// Apply is DependencyType.apply(originType).
func (*DependencyTypeObjT) Apply(originType OriginType) *DependencyType {
	return NewDependencyType1(originType)
}

// DependencyType is the case class DependencyType.
type DependencyType struct {
	assumptionType OriginType
	assertionType  OriginType
}

// NewDependencyType is DependencyType(assumptionType, assertionType).
func NewDependencyType(assumptionType OriginType, assertionType OriginType) *DependencyType {
	return &DependencyType{assumptionType: assumptionType, assertionType: assertionType}
}

// NewDependencyType1 is the secondary constructor DependencyType(originType).
func NewDependencyType1(originType OriginType) *DependencyType {
	return NewDependencyType(originType, originType)
}

// This is the auxiliary constructor def this(originType: OriginType) = this(originType, originType).
func (x *DependencyType) This(originType OriginType) *DependencyType {
	return NewDependencyType(originType, originType)
}

func (x *DependencyType) AssumptionType() OriginType { return x.assumptionType }
func (x *DependencyType) AssertionType() OriginType  { return x.assertionType }
func (*DependencyType) ProductPrefix() string        { return "DependencyType" }
func (x *DependencyType) ProductElements() []any {
	return []any{x.assumptionType, x.assertionType}
}
