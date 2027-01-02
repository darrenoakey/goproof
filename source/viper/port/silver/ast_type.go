// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/Type.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// Type is a Silver type. Scala: trait Type extends Hashable.
type Type interface {
	Hashable
	Is_Type()
	// Substitute takes a mapping of type variables to types and substitutes all
	// occurrences of those type variables with the corresponding type.
	Substitute(typVarsMap rt.Map[*TypeVar, Type]) Type
	// At the moment, there is no user-defined subtyping in Silver.
	IsSubtype(other Type) bool
	// Convenience method for checking subtypes
	IsSubtype2(other Typed) bool
	// IsConcrete: Is this a concrete type (i.e. no uninstantiated type variables)?
	IsConcrete() bool
	// TypeVariables: see utility.Types.typeVariables.
	TypeVariables() rt.Set[*TypeVar]
}

// TypeBase holds the lazy val of Type; concrete types embed it through their base.
type TypeBase struct {
	HashableBase
	typeVariables rt.Lazy[any]
 sourceTypeVars *sourceTypeVariableResult
}

func (*TypeBase) Is_Type() {}

// IsSubtype: see Type.isSubtype(other: Type).
func (b *TypeBase) IsSubtype(other Type) bool {
	self := b.Self().(Type)
    a,ak:=self.(*BackendType);c,ck:=other.(*BackendType)
    if ak&&sourceBackendTypeMarked(a)||ck&&sourceBackendTypeMarked(c){same,known:=sourceSingletonDomainSubtype(self,other);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source BackendType subtype"})};return same}
    lhs,lhsDomain:=self.(*DomainType);rhs,rhsDomain:=other.(*DomainType)
    if (lhsDomain&&ScopedSourceListDomainTypeMarked(lhs))||(rhsDomain&&ScopedSourceListDomainTypeMarked(rhs)){equal,known:=sourceSingletonDomainSubtype(self,other);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainType subtype"})};return equal}
    if (lhsDomain&&ScopedSourceEmptyDomainTypeMarked(lhs))||(rhsDomain&&ScopedSourceEmptyDomainTypeMarked(rhs)){
        equal,known:=sourceSingletonDomainSubtype(self,other);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual empty DomainType subtype"})};return equal
    }
    if (lhsDomain&&ScopedSourceVectorDomainTypeMarked(lhs))||(rhsDomain&&ScopedSourceVectorDomainTypeMarked(rhs)){
        equal,known:=sourceSingletonDomainSubtype(self,other)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source vector DomainType subtype"})};return equal
    }
    if (lhsDomain&&ScopedSourceDomainTypeMarked(lhs))||(rhsDomain&&ScopedSourceDomainTypeMarked(rhs)){
        equal,known:=sourceSingletonDomainSubtype(self,other)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source singleton DomainType subtype"})};return equal
    }
	if a, ok := self.(*DomainType); ok {
		if bb, ok := other.(*DomainType); ok {
			if a.domainName != bb.domainName {
				return false
			}
			for _, tv := range a.typVarsMap.Keys() {
				t1 := a.typVarsMap.Apply(tv)
				t2 := bb.typVarsMap.Get(tv)
				if !t2.IsDefined() || !t1.IsSubtype(t2.Get()) {
					return false
				}
			}
			return true
		}
	}
	if rt.Same(self, Wand) && rt.Same(other, Bool) {
		return true
	}
	return rt.Equal(self, other)
}

// IsSubtype2: Convenience method for checking subtypes.
func (b *TypeBase) IsSubtype2(other Typed) bool {
	return b.Self().(Type).IsSubtype(other.Typ())
}

// TypeVariables: lazy val typeVariables = Types.typeVariables(this).
func(b *TypeBase)sourceTypeBase()*TypeBase{return b}
func (b *TypeBase) TypeVariables() rt.Set[*TypeVar] {
 if b.sourceTypeVars!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source typeVariables native Set projection held"})}
 return b.typeVariables.Get(func() any { return Types.TypeVariables(b.Self().(Type)) }).(rt.Set[*TypeVar])
}

// BuiltInType is the base trait for types built into Silver.
type BuiltInType interface {
	Type
	Is_BuiltInType()
}

type BuiltInTypeBase struct{ TypeBase }

func (*BuiltInTypeBase) Is_BuiltInType() {}

// AtomicType is the base trait for atomic types.
type AtomicType interface {
	BuiltInType
	Is_AtomicType()
}

type AtomicTypeBase struct{ BuiltInTypeBase }

func (*AtomicTypeBase) Is_AtomicType()   {}
func (*AtomicTypeBase) IsConcrete() bool { return true }
func (b *AtomicTypeBase) Substitute(typVarsMap rt.Map[*TypeVar, Type]) Type {
	return b.Self().(Type)
}

// IntT is the type for integers.
type IntT struct {
	AtomicTypeBase
	_ byte
}

// Int is the type for integers.
var Int = newIntT()

func newIntT() *IntT {
	x := &IntT{}
	x.InitSelf(x)
	return x
}
func (*IntT) ProductPrefix() string  { return "Int" }
func (*IntT) ProductElements() []any { return nil }

// BoolT is the type for booleans.
type BoolT struct {
	AtomicTypeBase
	_ byte
}

// Bool is the type for booleans.
var Bool = newBoolT()

func newBoolT() *BoolT {
	x := &BoolT{}
	x.InitSelf(x)
	return x
}
func (*BoolT) ProductPrefix() string  { return "Bool" }
func (*BoolT) ProductElements() []any { return nil }

// PermT is the type for permissions.
type PermT struct {
	AtomicTypeBase
	_ byte
}

// Perm is the type for permissions.
var Perm = newPermT()

func newPermT() *PermT {
	x := &PermT{}
	x.InitSelf(x)
	return x
}
func (*PermT) ProductPrefix() string  { return "Perm" }
func (*PermT) ProductElements() []any { return nil }

// RefT is the type for references.
type RefT struct {
	AtomicTypeBase
	_ byte
}

// Ref is the type for references.
var Ref = newRefT()

func newRefT() *RefT {
	x := &RefT{}
	x.InitSelf(x)
	return x
}
func (*RefT) ProductPrefix() string  { return "Ref" }
func (*RefT) ProductElements() []any { return nil }

// InternalTypeObjT is the type used for internal nodes (e.g. typing predicate accesses) - should not be
// the type of any expression whose value is meaningful in the translation.
type InternalTypeObjT struct {
	AtomicTypeBase
	_ byte
}

// InternalTypeObj is the type used for internal nodes (e.g. typing predicate accesses) - should not be
// the type of any expression whose value is meaningful in the translation.
var InternalTypeObj = newInternalTypeObjT()

func newInternalTypeObjT() *InternalTypeObjT {
	x := &InternalTypeObjT{}
	x.InitSelf(x)
	return x
}
func (*InternalTypeObjT) ProductPrefix() string  { return "InternalType" }
func (*InternalTypeObjT) ProductElements() []any { return nil }

// WandT is the type for letwand-declared variables.
type WandT struct {
	AtomicTypeBase
	_ byte
}

// Wand is the type for letwand-declared variables.
var Wand = newWandT()

func newWandT() *WandT {
	x := &WandT{}
	x.InitSelf(x)
	return x
}
func (*WandT) ProductPrefix() string  { return "Wand" }
func (*WandT) ProductElements() []any { return nil }

// GenericType is the base type for collections and domain types.
type GenericType interface {
	Type
	Is_GenericType()
	GenericName() string
	TypVarsMap() rt.Map[*TypeVar, Type]
	TypeParameters() []*TypeVar
	TypeArguments() []Type
	// Substitute2 is GenericType.substitute, which overrides Type.substitute.
	Substitute2(s rt.Map[*TypeVar, Type]) GenericType
	// Make is the protected make(s).
	Make(s rt.Map[*TypeVar, Type]) GenericType
}

// GenericTypeBase holds the shared members of GenericType.
type GenericTypeBase struct{ TypeBase }

func (*GenericTypeBase) Is_GenericType() {}

// TypeArguments: typeParameters.map(typVarsMap(_)).
func (b *GenericTypeBase) TypeArguments() []Type {
	self := b.Self().(GenericType)
    if sourceSilverCollectionMarked(self){return sourceSilverCollectionArguments(self).Values()}
    if d,ok:=self.(*DomainType);ok&&ScopedSourceListDomainTypeMarked(d){return sourceListDomainTypeArguments(d).Values()}
    if d,ok:=self.(*DomainType);ok&&ScopedSourceEmptyDomainTypeMarked(d){return sourceEmptyDomainTypeArguments(d).Values()}
    if d,ok:=self.(*DomainType);ok&&ScopedSourceVectorDomainTypeMarked(d){return sourceVectorDomainTypeArguments(d).Values()}
    if d,ok:=self.(*DomainType);ok&&ScopedSourceDomainTypeMarked(d){return sourceDomainTypeArguments(d).Values()}
	var out []Type
	for _, tp := range self.TypeParameters() {
		out = append(out, self.TypVarsMap().Apply(tp))
	}
	return out
}

// Substitute: overrides Type.substitute by delegating to Substitute2.
func (b *GenericTypeBase) Substitute(s rt.Map[*TypeVar, Type]) Type {
	return b.Self().(GenericType).Substitute2(s)
}

// Substitute2: def substitute(s: Substitution): MyType = make(s).
func (b *GenericTypeBase) Substitute2(s rt.Map[*TypeVar, Type]) GenericType {
	return b.Self().(GenericType).Make(s)
}

// IsConcrete: override def isConcrete = typVarsMap.values.forall(_.isConcrete).
func (b *GenericTypeBase) IsConcrete() bool {
    if t,ok:=b.Self().(Type);ok&&sourceSilverCollectionMarked(t){return sourceSilverCollectionConcrete(t)}
    if d,ok:=b.Self().(*DomainType);ok&&ScopedSourceListDomainTypeMarked(d){return sourceListDomainTypeIsConcrete(d)}
    if d,ok:=b.Self().(*DomainType);ok&&ScopedSourceEmptyDomainTypeMarked(d){return sourceEmptyDomainTypeIsConcrete(d)}
    if d,ok:=b.Self().(*DomainType);ok&&ScopedSourceVectorDomainTypeMarked(d){return sourceVectorDomainTypeIsConcrete(d)}
    if d,ok:=b.Self().(*DomainType);ok&&ScopedSourceDomainTypeMarked(d){return sourceDomainTypeIsConcrete(d)}
	return rt.Forall(b.Self().(GenericType).TypVarsMap().Values(), func(t Type) bool { return t.IsConcrete() })
}

// CollectionType is the base type for collections.
type CollectionType interface {
	BuiltInType
	GenericType
	Is_CollectionType()
	ElementType() Type
	TypeParameter() *TypeVar
	// Make2 is the protected make(et: Type).
	Make2(et Type) CollectionType
}

// CollectionTypeBase holds the vals of CollectionType; concrete collections embed it.
type CollectionTypeBase struct {
	GenericTypeBase
    sourceCollectionType *sourceSilverCollectionTypeOwner
	typeParameter  *TypeVar
	typeParameters []*TypeVar
	typVarsMap     rt.Map[*TypeVar, Type]
}

func (*CollectionTypeBase) Is_BuiltInType()    {}
func (*CollectionTypeBase) Is_CollectionType() {}

// initCollectionType sets the vals of CollectionType; it is called by the constructors of the subclasses.
func (b *CollectionTypeBase) initCollectionType(elementType Type) {
	b.typeParameter = NewTypeVar("X")
	b.typeParameters = []*TypeVar{b.typeParameter}
	b.typVarsMap = rt.MapOf(rt.T2(b.typeParameter, elementType))
}

func (b *CollectionTypeBase) TypeParameter() *TypeVar            { return b.typeParameter }
func (b *CollectionTypeBase) TypeParameters() []*TypeVar         { return b.typeParameters }
func (b *CollectionTypeBase) TypVarsMap() rt.Map[*TypeVar, Type] { return b.typVarsMap }

// Make: protected def make(s : Substitution): MyType = make(typVarsMap(typeParameter).substitute(s)).
func (b *CollectionTypeBase) Make(s rt.Map[*TypeVar, Type]) GenericType {
    if b.sourceCollectionType!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual marked CollectionType native Make"})}
	return b.Self().(CollectionType).Make2(b.typVarsMap.Apply(b.typeParameter).Substitute(s))
}

// SeqType is the type for sequences.
type SeqType struct {
	CollectionTypeBase
	elementType Type
}

func NewSeqType(elementType Type) *SeqType {
	x := &SeqType{elementType: elementType}
	x.InitSelf(x)
	x.initCollectionType(elementType)
	return x
}
func (x *SeqType) ElementType() Type            { return x.elementType }
func (x *SeqType) Make2(et Type) CollectionType { return NewSeqType(et) }
func (*SeqType) GenericName() string            { return "Seq" }
func (*SeqType) ProductPrefix() string          { return "SeqType" }
func (x *SeqType) ProductElements() []any       { return []any{x.elementType} }
func (*SeqType) ConstructFrom(args []any) any   { return NewSeqType(rt.As[Type](args[0])) }

// SetType is the type for sets.
type SetType struct {
	CollectionTypeBase
	elementType Type
}

func NewSetType(elementType Type) *SetType {
	x := &SetType{elementType: elementType}
	x.InitSelf(x)
	x.initCollectionType(elementType)
	return x
}
func (x *SetType) ElementType() Type            { return x.elementType }
func (x *SetType) Make2(et Type) CollectionType { return NewSetType(et) }
func (*SetType) GenericName() string            { return "Set" }
func (*SetType) ProductPrefix() string          { return "SetType" }
func (x *SetType) ProductElements() []any       { return []any{x.elementType} }
func (*SetType) ConstructFrom(args []any) any   { return NewSetType(rt.As[Type](args[0])) }

// MultisetType is the type for multisets.
type MultisetType struct {
	CollectionTypeBase
	elementType Type
}

func NewMultisetType(elementType Type) *MultisetType {
	x := &MultisetType{elementType: elementType}
	x.InitSelf(x)
	x.initCollectionType(elementType)
	return x
}
func (x *MultisetType) ElementType() Type            { return x.elementType }
func (x *MultisetType) Make2(et Type) CollectionType { return NewMultisetType(et) }
func (*MultisetType) GenericName() string            { return "MultiSet" }
func (*MultisetType) ProductPrefix() string          { return "MultisetType" }
func (x *MultisetType) ProductElements() []any       { return []any{x.elementType} }
func (*MultisetType) ConstructFrom(args []any) any   { return NewMultisetType(rt.As[Type](args[0])) }

// MapType is the type of maps.
type MapType struct {
	GenericTypeBase
    sourceCollectionType *sourceSilverCollectionTypeOwner
	keyType            Type
	valueType          Type
	keyTypeParameter   *TypeVar
	valueTypeParameter *TypeVar
	typeParameters     []*TypeVar
	typVarsMap         rt.Map[*TypeVar, Type]
}

func NewMapType(keyType Type, valueType Type) *MapType {
	x := &MapType{keyType: keyType, valueType: valueType}
	x.InitSelf(x)
	x.keyTypeParameter = NewTypeVar("K")
	x.valueTypeParameter = NewTypeVar("E")
	x.typeParameters = []*TypeVar{x.keyTypeParameter, x.valueTypeParameter}
	x.typVarsMap = rt.MapOf(rt.T2(x.keyTypeParameter, keyType), rt.T2(x.valueTypeParameter, valueType))
	return x
}
func (*MapType) Is_BuiltInType()                      {}
func (x *MapType) KeyType() Type                      { return x.keyType }
func (x *MapType) ValueType() Type                    { return x.valueType }
func (x *MapType) KeyTypeParameter() *TypeVar         { return x.keyTypeParameter }
func (x *MapType) ValueTypeParameter() *TypeVar       { return x.valueTypeParameter }
func (*MapType) GenericName() string                  { return "Map" }
func (x *MapType) TypeParameters() []*TypeVar         { return x.typeParameters }
func (x *MapType) TypVarsMap() rt.Map[*TypeVar, Type] { return x.typVarsMap }
func (x *MapType) Make(s rt.Map[*TypeVar, Type]) GenericType {
    if x.sourceCollectionType!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual marked MapType native Make"})}
	return NewMapType(
		x.typVarsMap.Apply(x.keyTypeParameter).Substitute(s),
		x.typVarsMap.Apply(x.valueTypeParameter).Substitute(s),
	)
}
func (*MapType) ProductPrefix() string    { return "MapType" }
func (x *MapType) ProductElements() []any { return []any{x.keyType, x.valueType} }
func (*MapType) ConstructFrom(args []any) any {
	return NewMapType(rt.As[Type](args[0]), rt.As[Type](args[1]))
}

// DomainType is the type for user-defined domains. See also the companion object below, which allows passing a
// Domain - this should be used in general for creation (so that domainTypVars is guaranteed to be set correctly).
//
// domainName: The name of the underlying domain.
// partialTypVarsMap: Maps type parameters to (possibly concrete) types. May not map all type parameters, may
// even be empty.
type DomainType struct {
	GenericTypeBase
    sourceDomainType *scopedSourceDomainTypeOwner
    sourceVectorDomainType *scopedSourceVectorDomainTypeOwner
    sourceEmptyDomainType *scopedSourceEmptyDomainTypeOwner
    sourceListDomainType *scopedSourceListDomainTypeOwner
	domainName        string
	partialTypVarsMap rt.Map[*TypeVar, Type]
	typeParameters    []*TypeVar
	// Map each type parameter `A` to `partialTypVarsMap(A)`, if defined, otherwise to `A` itself.
	// `typVarsMap` thus contains a mapping for each type parameter.
	typVarsMap rt.Map[*TypeVar, Type]
	check      rt.Lazy[[]*ConsistencyError]
}

func NewDomainType(domainName string, partialTypVarsMap rt.Map[*TypeVar, Type], typeParameters []*TypeVar) *DomainType {
	x := &DomainType{domainName: domainName, partialTypVarsMap: partialTypVarsMap, typeParameters: typeParameters}
	x.InitSelf(x)
	pairs := make([]rt.Tuple2[*TypeVar, Type], 0, len(typeParameters))
	for _, tp := range typeParameters {
		pairs = append(pairs, rt.T2(tp, partialTypVarsMap.GetOrElse(tp, func() Type { return tp })))
	}
	x.typVarsMap = rt.MapOf(pairs...)
	return x
}

// Check: override lazy val check.
func (x *DomainType) Check() []*ConsistencyError {
    if ScopedSourceListDomainTypeMarked(x){return sourceListDomainTypeCheck(x)}
    if ScopedSourceEmptyDomainTypeMarked(x){return sourceEmptyDomainTypeCheck(x)}
    if ScopedSourceVectorDomainTypeMarked(x){return sourceVectorDomainTypeCheck(x)}
    if ScopedSourceDomainTypeMarked(x){return sourceDomainTypeCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		if !rt.Equal(rt.SetOf(x.typeParameters...), rt.SetOf(x.typVarsMap.Keys()...)) {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("%s doesn't equal %s",
				rt.Str(rt.SetOf(x.typeParameters...)), rt.Str(rt.SetOf(x.typVarsMap.Keys()...))), NoPosition)}
		}
		return nil
	})
}

func (x *DomainType) DomainName() string                        { return x.domainName }
func (x *DomainType) PartialTypVarsMap() rt.Map[*TypeVar, Type] { return x.partialTypVarsMap }
func (x *DomainType) TypeParameters() []*TypeVar                { return x.typeParameters }
func (x *DomainType) TypVarsMap() rt.Map[*TypeVar, Type]        { return x.typVarsMap }
func (x *DomainType) GenericName() string                       { return x.domainName }

// Make: returns this domain type but adds the type variable mappings from `newTypVarsMap` to those
// already existing in `this.typVarsMap`. Already existing mappings will not be overridden!
// For example, if the underlying domain has a type variable `A`, if `this.typVarsMap` contains
// `A -> Int` and if `newTypVarsMap` contains `A -> Bool`, then the result will still include
// the mapping `A -> Int`.
func (x *DomainType) Make(newTypVarsMap rt.Map[*TypeVar, Type]) GenericType {
    if ScopedSourceListDomainTypeMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainType native Make map"})}
	rt.Assert(rt.Equal(rt.SetOf(x.typVarsMap.Keys()...), rt.SetOf(x.typeParameters...)), nil)
	pairs := make([]rt.Tuple2[*TypeVar, Type], 0, len(x.typVarsMap.Keys()))
	for _, k := range x.typVarsMap.Keys() {
		pairs = append(pairs, rt.T2(k, x.typVarsMap.Apply(k).Substitute(newTypVarsMap)))
	}
	return NewDomainType(x.domainName, rt.MapOf(pairs...), x.typeParameters)
}

func (*DomainType) ProductPrefix() string { return "DomainType" }
func (x *DomainType) ProductElements() []any {
	return []any{x.domainName, x.partialTypVarsMap}
}
func (*DomainType) ConstructFrom(args []any) any {
	return NewDomainType(rt.As[string](args[0]), rt.As[rt.Map[*TypeVar, Type]](args[1]), rt.CastSeq[*TypeVar](args[2]))
}

// DomainTypeObjT is the companion object of DomainType.
type DomainTypeObjT struct{ _ byte }

var DomainTypeObj = &DomainTypeObjT{}

// Apply builds a DomainType for the given Domain: DomainType(domain.name, typVarsMap)(domain.typVars).
func (*DomainTypeObjT) Apply(domain *Domain, typVarsMap rt.Map[*TypeVar, Type]) *DomainType {
	return NewDomainType(domain.Name(), typVarsMap, domain.TypVars())
}

// TypeVar is a type variable.
type TypeVar struct {
	TypeBase
	name string
}

func NewTypeVar(name string) *TypeVar {
	x := &TypeVar{name: name}
	x.InitSelf(x)
	return x
}
func (x *TypeVar) Name() string   { return x.name }
func (*TypeVar) IsConcrete() bool { return false }
func (x *TypeVar) Substitute(typVarsMap rt.Map[*TypeVar, Type]) Type {
	return typVarsMap.GetOrElse(x, func() Type { return x })
}
func (*TypeVar) ProductPrefix() string    { return "TypeVar" }
func (x *TypeVar) ProductElements() []any { return []any{x.name} }
func (*TypeVar) ConstructFrom(args []any) any {
	return NewTypeVar(rt.As[string](args[0]))
}

// BackendType is a type implemented by a backend.
type BackendType struct {
	AtomicTypeBase
    sourceBackendType *sourceBackendTypeOwner
	viperName       string
	interpretations rt.Map[string, string]
}

func NewBackendType(viperName string, interpretations rt.Map[string, string]) *BackendType {
	x := &BackendType{viperName: viperName, interpretations: interpretations}
	x.InitSelf(x)
	return x
}
func (x *BackendType) ViperName() string                       { return x.viperName }
func (x *BackendType) Interpretations() rt.Map[string, string] { return x.interpretations }
func (*BackendType) ProductPrefix() string                     { return "BackendType" }
func (x *BackendType) ProductElements() []any {
	return []any{x.viperName, x.interpretations}
}
func (*BackendType) ConstructFrom(args []any) any {
	return NewBackendType(rt.As[string](args[0]), rt.As[rt.Map[string, string]](args[1]))
}

// ExtensionType is a generic type to extend the AST. New type-typed AST nodes can be defined by
// creating new case classes extending this trait.
type ExtensionType interface {
	Type
	Is_ExtensionType()
	// GetAstType: def getAstType: Type = ???
	GetAstType() Type
	// PrettyPrint: def prettyPrint: PrettyPrintPrimitives#Cont = ???
	PrettyPrint() Cont
}

// ExtensionTypeBase holds the concrete members of the trait ExtensionType; both are `???` upstream.
type ExtensionTypeBase struct{ TypeBase }

func (*ExtensionTypeBase) Is_ExtensionType() {}
func (*ExtensionTypeBase) GetAstType() Type {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExtensionTypeBase) PrettyPrint() Cont {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
