// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/resolution/MemberResolution.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl. `attr`/`paramAttr` values are lazily built cached
// attributes (paramAttr keyed by (bool, Type)). Scala's Map[Type, X] is keyed by the
// type's rendering (typeKeyOf), as LookupTable does for internal types.
package implementation

import (
	"fmt"
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/frontend"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

type memberResolutionAttrs struct {
	fieldSuffix          func(bool) func(st.Type) *resolution.AdvancedMemberSet[st.StructMember]
	structMemberSet      *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.StructMember]]
	adtSuffix            func(st.Type) *resolution.AdvancedMemberSet[st.AdtMember]
	adtMemberSet         *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.AdtMember]]
	adtConstructorSuffix func(st.Type) *resolution.AdvancedMemberSet[*st.AdtClause]
	adtConstructorSet    *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[*st.AdtClause]]
	domainFunctionSuffix func(st.Type) *resolution.AdvancedMemberSet[*st.DomainFunction]
	domainFunctionSet    *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[*st.DomainFunction]]
	receiverMethodSetMap     map[string]*resolution.AdvancedMemberSet[st.TypeMember]
	builtInReceiverMethodSets []st.BuiltInMethodLike
	receiverPredicateSetMap  map[string]*resolution.AdvancedMemberSet[st.TypeMember]
	builtInReceiverPredicateSets []st.BuiltInMethodLike
	receiverSet          *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.TypeMember]]
	interfaceMethodSetAttr *sourcebase.CachedAttribute[*st.InterfaceT, *resolution.AdvancedMemberSet[st.TypeMember]]
	pastPromotionsMethodSuffix *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.TypeMember]]
	pastPromotedFields       func(st.Type) *resolution.AdvancedMemberSet[st.StructMember]
	pastPromotedAdtMembers   func(st.Type) *resolution.AdvancedMemberSet[st.AdtMember]
	pastPromotedAdtConstructors func(st.Type) *resolution.AdvancedMemberSet[*st.AdtClause]
	pastPromotedDomainFunctions func(st.Type) *resolution.AdvancedMemberSet[*st.DomainFunction]
	pastPromotedMethods      func(st.Type) *resolution.AdvancedMemberSet[st.TypeMember]
	nonAddressableMethodSet *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.TypeMember]]
	addressableMethodSet    *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.TypeMember]]
	tryUnqualifiedPackageLookup *sourcebase.CachedAttribute[*ast.PIdnUse, st.Entity]
	mapsOnce                bool
}

// typeKeyOf keys a Scala Map[Type, X]: the type's rendering.
func typeKeyOf(t st.Type) string { return t.String() }

// CreateField ... mirror the overrides of the same name (lines 27-42).
func (t *TypeInfoImpl) CreateField(decl *ast.PFieldDecl) *st.Field { return t.DefEntity().Apply(decl.Id).(*st.Field) }
func (t *TypeInfoImpl) CreateEmbbed(decl *ast.PEmbeddedDecl) *st.Embbed { return t.DefEntity().Apply(decl.Id).(*st.Embbed) }
func (t *TypeInfoImpl) CreateMethodImpl(decl *ast.PMethodDecl) *st.MethodImpl { return st.NewMethodImpl(decl, t.IsGhostDef(decl), t) }
func (t *TypeInfoImpl) CreateMethodSpec(spec *ast.PMethodSig) *st.MethodSpec { return t.DefEntity().Apply(spec.Id).(*st.MethodSpec) }
func (t *TypeInfoImpl) CreateMPredImpl(decl *ast.PMPredicateDecl) *st.MPredicateImpl { return st.NewMPredicateImpl(decl, t) }
func (t *TypeInfoImpl) CreateMPredSpec(spec *ast.PMPredicateSig) *st.MPredicateSpec { return t.DefEntity().Apply(spec.Id).(*st.MPredicateSpec) }

// fieldSuffix mirrors `private val fieldSuffix: Type => AdvancedMemberSet[StructMember]`
// with its `paramAttr[Boolean, Type, AdvancedMemberSet[StructMember]]`.
func (t *TypeInfoImpl) fieldSuffix(pastDeref bool) func(st.Type) *resolution.AdvancedMemberSet[st.StructMember] {
	return func(typ st.Type) *resolution.AdvancedMemberSet[st.StructMember] {
		switch tt := typ.(type) {
		case *st.DeclaredT:
			return t.fieldSuffix(pastDeref)(tt.Context().(info.ExternalTypeInfo).SymbType(tt.Decl().GetRight())).Surface()
		case st.PointerT:
			if !pastDeref {
				return t.fieldSuffix(true)(tt.Elem()).Ref()
			}
		case *st.StructT:
			es, fs := tt.Decl().Embedded(), tt.Decl().Fields()
			fields := make([]st.StructMember, 0, fs.Len())
			for _, f := range fs.Values() {
				fields = append(fields, tt.Context().(info.ExternalTypeInfo).CreateField(f))
			}
			fieldSet := resolution.AdvancedMemberSetInit[st.StructMember](fields)
			embbeds := make([]st.StructMember, 0, es.Len())
			for _, e := range es.Values() {
				embbeds = append(embbeds, tt.Context().(info.ExternalTypeInfo).CreateEmbbed(e))
			}
			return fieldSet.Union(resolution.AdvancedMemberSetInit[st.StructMember](embbeds))
		}
		return resolution.AdvancedMemberSetEmpty[st.StructMember]()
	}
}

// StructMemberSet mirrors `val structMemberSet`.
func (t *TypeInfoImpl) StructMemberSet() *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.StructMember]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.structMemberSet == nil {
		t.memberRes.structMemberSet = sourcebase.AttrWithName[st.Type]("structMemberSet", func(typ st.Type) *resolution.AdvancedMemberSet[st.StructMember] {
			if single, ok := st.Single.Unapply(typ); ok {
				return t.fieldSuffix(false)(single).Union(t.pastPromotedFieldsAttr()(single))
			}
			return resolution.AdvancedMemberSetEmpty[st.StructMember]()
		})
	}
	return t.memberRes.structMemberSet
}

// adtClauseMemberSet mirrors `private def adtClauseMemberSet(decl, typeDecl, adtDecl, ctx)`.
func adtClauseMemberSet(decl *ast.PAdtClause, typeDecl *ast.PTypeDef, adtDecl *ast.PAdtType, ctx st.ExternalTypeInfo) *resolution.AdvancedMemberSet[st.AdtMember] {
	var fields []st.AdtMember
	for _, a := range decl.Args.Values() {
		for _, f := range a.Fields.Values() {
			fields = append(fields, st.NewAdtDestructor(f, typeDecl, adtDecl, ctx))
		}
	}
	discriminator := st.NewAdtDiscriminator(decl, typeDecl, adtDecl, ctx)
	members := append([]st.AdtMember{discriminator}, fields...)
	return resolution.AdvancedMemberSetInit[st.AdtMember](members)
}

// adtSuffix mirrors `adtSuffix` (the private val of the same shape as fieldSuffix).
func (t *TypeInfoImpl) adtSuffix(typ st.Type) *resolution.AdvancedMemberSet[st.AdtMember] {
	return t.adtSuffixWithDeref(typ, false)
}

func (t *TypeInfoImpl) adtSuffixWithDeref(typ st.Type, pastDeref bool) *resolution.AdvancedMemberSet[st.AdtMember] {
	switch tt := typ.(type) {
	case *st.DeclaredT:
		return t.adtSuffixWithDeref(tt.Context().(info.ExternalTypeInfo).SymbType(tt.Decl().GetRight()), pastDeref).Surface()
	case st.PointerT:
		if !pastDeref {
			return t.adtSuffixWithDeref(tt.Elem(), true).Ref()
		}
	case *st.AdtT:
		return adtClauseMembers(tt)
	case *st.AdtClauseT:
		return adtClauseMemberSet(tt.Decl(), tt.TypeDecl(), tt.AdtDecl(), tt.Context())
	}
	return resolution.AdvancedMemberSetEmpty[st.AdtMember]()
}

func adtClauseMembers(a *st.AdtT) *resolution.AdvancedMemberSet[st.AdtMember] {
	clauseMemberSets := make([]*resolution.AdvancedMemberSet[st.AdtMember], 0, a.AdtDecl().Clauses.Len())
	for _, clause := range a.AdtDecl().Clauses.Values() {
		clauseMemberSets = append(clauseMemberSets, adtClauseMemberSet(clause, a.Decl(), a.AdtDecl(), a.Context()))
	}
	return resolution.AdvancedMemberSetUnion(clauseMemberSets)
}

// AdtMemberSet mirrors `lazy val adtMemberSet`.
func (t *TypeInfoImpl) AdtMemberSet() *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.AdtMember]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.adtMemberSet == nil {
		t.memberRes.adtMemberSet = sourcebase.AttrWithName[st.Type]("adtMemberSet", func(typ st.Type) *resolution.AdvancedMemberSet[st.AdtMember] {
			if single, ok := st.Single.Unapply(typ); ok {
				return t.adtSuffix(single).Union(t.pastPromotedAdtMembersAttr()(single))
			}
			return resolution.AdvancedMemberSetEmpty[st.AdtMember]()
		})
	}
	return t.memberRes.adtMemberSet
}

// adtConstructorSuffix mirrors `private def adtConstructorSuffix(t)`.
func (t *TypeInfoImpl) adtConstructorSuffix(typ st.Type) *resolution.AdvancedMemberSet[*st.AdtClause] {
	if a, ok := typ.(*st.AdtT); ok {
		var clauses []*st.AdtClause
		for _, clause := range a.AdtDecl().Clauses.Values() {
			clauses = append(clauses, st.NewAdtClause(clause, a.Decl(), a.Context()))
		}
		return resolution.AdvancedMemberSetInit[*st.AdtClause](clauses)
	}
	return resolution.AdvancedMemberSetEmpty[*st.AdtClause]()
}

// AdtConstructorSet mirrors `lazy val adtConstructorSet`.
func (t *TypeInfoImpl) AdtConstructorSet() *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[*st.AdtClause]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.adtConstructorSet == nil {
		t.memberRes.adtConstructorSet = sourcebase.AttrWithName[st.Type]("adtConstructorSet", func(typ st.Type) *resolution.AdvancedMemberSet[*st.AdtClause] {
			if single, ok := st.Single.Unapply(typ); ok {
				return t.adtConstructorSuffix(single).Union(t.pastPromotedAdtConstructorsAttr()(single))
			}
			return resolution.AdvancedMemberSetEmpty[*st.AdtClause]()
		})
	}
	return t.memberRes.adtConstructorSet
}

// domainFunctionSuffix mirrors `private def domainFunctionSuffix(t)`.
func (t *TypeInfoImpl) domainFunctionSuffix(typ st.Type) *resolution.AdvancedMemberSet[*st.DomainFunction] {
	if d, ok := typ.(*st.DomainT); ok {
		var funcs []*st.DomainFunction
		for _, f := range d.Decl().Funcs.Values() {
			funcs = append(funcs, st.NewDomainFunction(f, d.Decl(), d.Context()))
		}
		return resolution.AdvancedMemberSetInit[*st.DomainFunction](funcs)
	}
	return resolution.AdvancedMemberSetEmpty[*st.DomainFunction]()
}

// DomainFunctionSet mirrors `lazy val domainFunctionSet`.
func (t *TypeInfoImpl) DomainFunctionSet() *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[*st.DomainFunction]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.domainFunctionSet == nil {
		t.memberRes.domainFunctionSet = sourcebase.AttrWithName[st.Type]("domainFunctionSet", func(typ st.Type) *resolution.AdvancedMemberSet[*st.DomainFunction] {
			if single, ok := st.Single.Unapply(typ); ok {
				return t.domainFunctionSuffix(single).Union(t.pastPromotedDomainFunctionsAttr()(single))
			}
			return resolution.AdvancedMemberSetEmpty[*st.DomainFunction]()
		})
	}
	return t.memberRes.domainFunctionSet
}

// initReceiverMaps mirrors `private lazy val receiverMethodSetMap` and `receiverPredicateSetMap`.
func (t *TypeInfoImpl) initReceiverMaps() {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.mapsOnce {
		return
	}
	root := t.tree.Root().(*ast.PPackage)
	methods := map[string][]st.TypeMember{}
	for _, m := range root.Declarations().Values() {
		var decl *ast.PMethodDecl
		switch d := m.(type) {
		case *ast.PMethodDecl:
			decl = d
		case *ast.PExplicitGhostMember:
			if md, ok := d.Member.(*ast.PMethodDecl); ok {
				decl = md
			}
		}
		if decl == nil {
			continue
		}
		impl := t.CreateMethodImpl(decl)
		k := typeKeyOf(t.MiscType(decl.Receiver))
		methods[k] = append(methods[k], impl)
	}
	t.memberRes.receiverMethodSetMap = map[string]*resolution.AdvancedMemberSet[st.TypeMember]{}
	for k, ms := range methods {
		t.memberRes.receiverMethodSetMap[k] = resolution.AdvancedMemberSetInit[st.TypeMember](ms)
	}
	var builtInMethods []st.BuiltInMethodLike
	for _, m := range st.BuiltInMembers() {
		if tag, ok := m.(st.BuiltInMethodTag); ok {
			builtInMethods = append(builtInMethods, st.NewBuiltInMethod(tag, root, t))
		}
	}
	t.memberRes.builtInReceiverMethodSets = builtInMethods

	preds := map[string][]st.TypeMember{}
	for _, m := range root.Declarations().Values() {
		if p, ok := m.(*ast.PMPredicateDecl); ok {
			impl := t.CreateMPredImpl(p)
			k := typeKeyOf(t.MiscType(p.Receiver))
			preds[k] = append(preds[k], impl)
		}
	}
	t.memberRes.receiverPredicateSetMap = map[string]*resolution.AdvancedMemberSet[st.TypeMember]{}
	for k, ms := range preds {
		t.memberRes.receiverPredicateSetMap[k] = resolution.AdvancedMemberSetInit[st.TypeMember](ms)
	}
	var builtInPreds []st.BuiltInMethodLike
	for _, m := range st.BuiltInMembers() {
		if tag, ok := m.(st.BuiltInMPredicateTag); ok {
			builtInPreds = append(builtInPreds, st.NewBuiltInMPredicate(tag, root, t))
		}
	}
	t.memberRes.builtInReceiverPredicateSets = builtInPreds
	t.memberRes.mapsOnce = true
}

// BuiltInReceiverMethodSet mirrors `def builtInReceiverMethodSet(recv)`.
func (t *TypeInfoImpl) BuiltInReceiverMethodSet(recv st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
	t.initReceiverMaps()
	var defined []st.TypeMember
	for _, p := range t.memberRes.builtInReceiverMethodSets {
		if _, ok := t.TypOfBuiltInMemberTag(p.Tag()).Typing().Lift()([]st.Type{recv}); ok {
			defined = append(defined, p)
		}
	}
	return resolution.AdvancedMemberSetInit[st.TypeMember](defined)
}

// ReceiverMethodSet mirrors `def receiverMethodSet(recv)`.
func (t *TypeInfoImpl) ReceiverMethodSet(recv st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
	t.initReceiverMaps()
	set := t.memberRes.receiverMethodSetMap[typeKeyOf(recv)]
	if set == nil {
		set = resolution.AdvancedMemberSetEmpty[st.TypeMember]()
	}
	return set.Union(t.BuiltInReceiverMethodSet(recv))
}

// BuiltInReceiverPredicateSet mirrors `def builtInReceiverPredicateSet(recv)`.
func (t *TypeInfoImpl) BuiltInReceiverPredicateSet(recv st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
	t.initReceiverMaps()
	var defined []st.TypeMember
	for _, p := range t.memberRes.builtInReceiverPredicateSets {
		if _, ok := t.TypOfBuiltInMemberTag(p.Tag()).Typing().Lift()([]st.Type{recv}); ok {
			defined = append(defined, p)
		}
	}
	return resolution.AdvancedMemberSetInit[st.TypeMember](defined)
}

// ReceiverPredicateSet mirrors `def receiverPredicateSet(recv)`.
func (t *TypeInfoImpl) ReceiverPredicateSet(recv st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
	t.initReceiverMaps()
	set := t.memberRes.receiverPredicateSetMap[typeKeyOf(recv)]
	if set == nil {
		set = resolution.AdvancedMemberSetEmpty[st.TypeMember]()
	}
	return set.Union(t.BuiltInReceiverPredicateSet(recv))
}

// ReceiverSet mirrors `lazy val receiverSet`.
func (t *TypeInfoImpl) ReceiverSet() *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.TypeMember]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.receiverSet == nil {
		t.memberRes.receiverSet = sourcebase.AttrWithName[st.Type]("receiverSet", func(typ st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
			return t.ReceiverMethodSet(typ).Union(t.ReceiverPredicateSet(typ))
		})
	}
	return t.memberRes.receiverSet
}

// InterfaceMethodSet mirrors `def interfaceMethodSet(t) = t.context.localInterfaceMethodSet(t)`.
func (t *TypeInfoImpl) InterfaceMethodSet(itf *st.InterfaceT) *resolution.AdvancedMemberSet[st.TypeMember] {
	return itf.Context().(info.ExternalTypeInfo).LocalInterfaceMethodSet(itf)
}

// LocalInterfaceMethodSet mirrors `override def localInterfaceMethodSet(t)`.
func (t *TypeInfoImpl) LocalInterfaceMethodSet(itf *st.InterfaceT) *resolution.AdvancedMemberSet[st.TypeMember] {
	if itf.Context() != st.ExternalTypeInfo(t) {
		util.Violation("interface " + itf.Decl().String() + " does not belong to this context")
	}
	return t.interfaceMethodSetAttr().Apply(itf)
}

func (t *TypeInfoImpl) interfaceMethodSetAttr() *sourcebase.CachedAttribute[*st.InterfaceT, *resolution.AdvancedMemberSet[st.TypeMember]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.interfaceMethodSetAttr == nil {
		t.memberRes.interfaceMethodSetAttr = sourcebase.AttrWithName[*st.InterfaceT]("interfaceMethodSetAttr", func(itf *st.InterfaceT) *resolution.AdvancedMemberSet[st.TypeMember] {
			es, methSpecs, predSpecs := itf.Decl().Embedded.Values(), itf.Decl().MethSpecs.Values(), itf.Decl().PredSpecs.Values()
			ctxt := itf.Context().(info.ExternalTypeInfo)
			ms := make([]st.TypeMember, 0, len(methSpecs))
			for _, m := range methSpecs {
				ms = append(ms, ctxt.CreateMethodSpec(m))
			}
			methods := resolution.AdvancedMemberSetInit[st.TypeMember](ms)
			ps := make([]st.TypeMember, 0, len(predSpecs))
			for _, m := range predSpecs {
				ps = append(ps, ctxt.CreateMPredSpec(m))
			}
			topLevel := methods.Union(resolution.AdvancedMemberSetInit[st.TypeMember](ps))
			sets := []*resolution.AdvancedMemberSet[st.TypeMember]{topLevel}
			for _, e := range es {
				itf2 := t.embeddedInterfaceType(e)
				sets = append(sets, t.InterfaceMethodSet(itf2).PromoteItf(e.Typ.GetName()))
			}
			return resolution.AdvancedMemberSetUnion(sets)
		})
	}
	return t.memberRes.interfaceMethodSetAttr
}

// embeddedInterfaceType mirrors the `entity(e.typ.id) match { case NamedType(PTypeDef(t: PInterfaceType, _), _, ownerCtxt) => ... }` body.
func (t *TypeInfoImpl) embeddedInterfaceType(e *ast.PInterfaceName) *st.InterfaceT {
	entity := t.Entity().Apply(e.Typ.GetIdentifier())
	if nt, ok := entity.(*st.NamedType); ok {
		if td, ok := nt.TypeDecl().(*ast.PTypeDef); ok {
			if decl, ok := td.Right.(*ast.PInterfaceType); ok {
				ownerCtxt := nt.Context().(info.ExternalTypeInfo)
				other := ownerCtxt.SymbType(decl)
				if itf, ok := other.(*st.InterfaceT); ok {
					return itf
				}
				util.Violation(fmt.Sprintf("expected interface type, but got %v", other))
			}
		}
	}
	panic(rt.NewMatchError(entity))
}

// makePastPromotions mirrors `private def makePastPromotions[M](cont)`.
func makePastPromotions[M st.TypeMember](t *TypeInfoImpl, cont func(st.Type) *resolution.AdvancedMemberSet[M]) func(st.Type) *resolution.AdvancedMemberSet[M] {
	var attribute func(bool) func(st.Type) *resolution.AdvancedMemberSet[M]
	attribute = func(pastDeref bool) func(st.Type) *resolution.AdvancedMemberSet[M] {
		return func(typ st.Type) *resolution.AdvancedMemberSet[M] {
			switch tt := typ.(type) {
			case *st.DeclaredT:
				return attribute(pastDeref)(tt.Context().(info.ExternalTypeInfo).SymbType(tt.Decl().GetRight())).Surface()
			case st.PointerT:
				if !pastDeref {
					return attribute(true)(tt.Elem()).Ref()
				}
			case *st.StructT:
				ctxt := tt.Context().(info.ExternalTypeInfo)
				var sets []*resolution.AdvancedMemberSet[M]
				for _, e := range tt.Decl().Embedded().Values() {
					et := ctxt.TypOfMisc(e.Typ)
					sets = append(sets, cont(et).Union(attribute(false)(et)).Promote(ctxt.CreateEmbbed(e)))
				}
				return resolution.AdvancedMemberSetUnion(sets)
			case *st.InterfaceT:
				if !pastDeref {
					return cont(tt)
				}
			}
			return resolution.AdvancedMemberSetEmpty[M]()
		}
	}
	return attribute(false)
}

// pastPromotionsMethodSuffix mirrors `private val pastPromotionsMethodSuffix`.
func (t *TypeInfoImpl) pastPromotionsMethodSuffix() *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.TypeMember]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.pastPromotionsMethodSuffix == nil {
		t.memberRes.pastPromotionsMethodSuffix = sourcebase.AttrWithName[st.Type]("pastPromotionsMethodSuffix", func(typ st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
			switch tt := typ.(type) {
			case *st.InterfaceT:
				return t.InterfaceMethodSet(tt)
			case *st.PointerT:
				return t.ReceiverSet().Apply(tt).Union(t.ReceiverSet().Apply(tt.Elem()).Ref())
			}
			return t.ReceiverSet().Apply(typ).Union(t.ReceiverSet().Apply(st.NewActualPointerT(typ)).Deref())
		})
	}
	return t.memberRes.pastPromotionsMethodSuffix
}

func (t *TypeInfoImpl) pastPromotedFieldsAttr() func(st.Type) *resolution.AdvancedMemberSet[st.StructMember] {
	if t.memberRes.pastPromotedFields == nil {
		t.memberRes.pastPromotedFields = makePastPromotions[st.StructMember](t, t.fieldSuffix(false))
	}
	return t.memberRes.pastPromotedFields
}
func (t *TypeInfoImpl) pastPromotedAdtMembersAttr() func(st.Type) *resolution.AdvancedMemberSet[st.AdtMember] {
	if t.memberRes.pastPromotedAdtMembers == nil {
		t.memberRes.pastPromotedAdtMembers = makePastPromotions[st.AdtMember](t, t.adtSuffix)
	}
	return t.memberRes.pastPromotedAdtMembers
}
func (t *TypeInfoImpl) pastPromotedAdtConstructorsAttr() func(st.Type) *resolution.AdvancedMemberSet[*st.AdtClause] {
	if t.memberRes.pastPromotedAdtConstructors == nil {
		t.memberRes.pastPromotedAdtConstructors = makePastPromotions[*st.AdtClause](t, t.adtConstructorSuffix)
	}
	return t.memberRes.pastPromotedAdtConstructors
}
func (t *TypeInfoImpl) pastPromotedDomainFunctionsAttr() func(st.Type) *resolution.AdvancedMemberSet[*st.DomainFunction] {
	if t.memberRes.pastPromotedDomainFunctions == nil {
		t.memberRes.pastPromotedDomainFunctions = makePastPromotions[*st.DomainFunction](t, t.domainFunctionSuffix)
	}
	return t.memberRes.pastPromotedDomainFunctions
}
func (t *TypeInfoImpl) pastPromotedMethodsAttr() func(st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
	if t.memberRes.pastPromotedMethods == nil {
		t.memberRes.pastPromotedMethods = makePastPromotions[st.TypeMember](t, t.pastPromotionsMethodSuffix().Apply)
	}
	return t.memberRes.pastPromotedMethods
}

// NonAddressableMethodSet mirrors `val nonAddressableMethodSet`.
func (t *TypeInfoImpl) NonAddressableMethodSet() *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.TypeMember]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.nonAddressableMethodSet == nil {
		t.memberRes.nonAddressableMethodSet = sourcebase.AttrWithName[st.Type]("nonAddressableMethodSet", func(typ st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
			single, ok := st.Single.Unapply(typ)
			if !ok {
				return resolution.AdvancedMemberSetEmpty[st.TypeMember]()
			}
			var right *resolution.AdvancedMemberSet[st.TypeMember]
			if pt, isPtr := single.(*st.PointerT); isPtr {
				right = t.ReceiverSet().Apply(pt).Union(t.ReceiverSet().Apply(pt.Elem()).Ref())
			} else {
				right = t.ReceiverSet().Apply(single)
			}
			return t.pastPromotedMethodsAttr()(single).Union(right)
		})
	}
	return t.memberRes.nonAddressableMethodSet
}

// AddressableMethodSet mirrors `val addressableMethodSet`.
func (t *TypeInfoImpl) AddressableMethodSet() *sourcebase.CachedAttribute[st.Type, *resolution.AdvancedMemberSet[st.TypeMember]] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.addressableMethodSet == nil {
		t.memberRes.addressableMethodSet = sourcebase.AttrWithName[st.Type]("addressableMethodSet", func(typ st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
			single, ok := st.Single.Unapply(typ)
			if !ok {
				return resolution.AdvancedMemberSetEmpty[st.TypeMember]()
			}
			var right *resolution.AdvancedMemberSet[st.TypeMember]
			if pt, isPtr := single.(*st.PointerT); isPtr {
				right = t.ReceiverSet().Apply(pt).Union(t.ReceiverSet().Apply(pt.Elem()).Ref())
			} else {
				right = t.ReceiverSet().Apply(single).Union(t.ReceiverSet().Apply(st.NewActualPointerT(single)).Deref())
			}
			return t.pastPromotedMethodsAttr()(single).Union(right)
		})
	}
	return t.memberRes.addressableMethodSet
}

// LocalMemberSet mirrors `override def localMemberSet(t) = nonAddressableMethodSet(t)`.
func (t *TypeInfoImpl) LocalMemberSet(typ st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
	return t.NonAddressableMethodSet().Apply(typ)
}

// MemberSet mirrors `override def memberSet(t)`.
func (t *TypeInfoImpl) MemberSet(typ st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
	context := t.getMethodReceiverContext(typ)
	return context.(info.ExternalTypeInfo).LocalMemberSet(typ)
}

// GetMember mirrors `def getMember(t: Type, name: String): Option[(TypeMember, Vector[MemberPath])] =
// memberSet(t).lookupWithPath(name)` (TypeInfo.scala:34). The interface info.TypeInfo declares it
// (type_info.go:51) and desugar's member-proof translation calls it; the body is the pinned delegation to the
// two already-ported parts, MemberSet and AdvancedMemberSet.LookupWithPath.
func (t *TypeInfoImpl) GetMember(typ st.Type, name string) (st.TypeMember, []resolution.MemberPath, bool) {
	return t.MemberSet(typ).LookupWithPath(name)
}

// TryFieldLookup mirrors `def tryFieldLookup(t, id)`.
func (t *TypeInfoImpl) TryFieldLookup(typ st.Type, id *ast.PIdnUse) (st.StructMember, []resolution.MemberPath, bool) {
	return t.StructMemberSet().Apply(typ).LookupWithPath(id.Name)
}

// TryAdtMemberLookup mirrors `def tryAdtMemberLookup(t, id)`.
func (t *TypeInfoImpl) TryAdtMemberLookup(typ st.Type, id *ast.PIdnUse) (st.AdtMember, []resolution.MemberPath, bool) {
	return t.AdtMemberSet().Apply(typ).LookupWithPath(id.Name)
}

// TryMethodLikeLookupExpr mirrors `def tryMethodLikeLookup(e: PExpression, id)`: returns
// (addressable, nonAddressable), each (member, path, ok).
func (t *TypeInfoImpl) TryMethodLikeLookupExpr(e ast.PExpression, id *ast.PIdnUse) (st.TypeMember, []resolution.MemberPath, bool, st.TypeMember, []resolution.MemberPath, bool) {
	if t.WellDefExpr(e).Valid() {
		typ := t.ExprType(e)
		context := t.getMethodReceiverContext(typ).(info.ExternalTypeInfo)
		am, ap, aok := context.TryAddressableMethodLikeLookup(typ, id)
		nm, np, nok := context.TryNonAddressableMethodLikeLookup(typ, id)
		return am, ap, aok, nm, np, nok
	}
	return nil, nil, false, nil, nil, false
}

// TryMethodLikeLookup mirrors `def tryMethodLikeLookup(e: Type, id)`.
func (t *TypeInfoImpl) TryMethodLikeLookup(typ st.Type, id *ast.PIdnUse) (st.TypeMember, []resolution.MemberPath, bool) {
	context := t.getMethodReceiverContext(typ)
	return context.(info.ExternalTypeInfo).TryNonAddressableMethodLikeLookup(typ, id)
}

// TryMethodLikeLookupPType mirrors `def tryMethodLikeLookup(e: PType, id) = tryMethodLikeLookup(typeSymbType(e), id)`.
func (t *TypeInfoImpl) TryMethodLikeLookupPType(e ast.PType, id *ast.PIdnUse) (st.Entity, []resolution.MemberPath, bool) {
	m, p, ok := t.TryMethodLikeLookup(t.TypeSymbType(e), id)
	return m, p, ok
}

// getMethodReceiverContext mirrors `@tailrec private def getMethodReceiverContext(t)`.
func (t *TypeInfoImpl) getMethodReceiverContext(typ st.Type) st.ExternalTypeInfo {
	if single, ok := st.Single.Unapply(typ); ok {
		switch ct := single.(type) {
		case st.ContextualType:
			return ct.Context()
		case st.PointerT:
			return t.getMethodReceiverContext(ct.Elem())
		}
	}
	return t
}

// TryDotLookup mirrors `def tryDotLookup(b, id): Option[(Entity, Vector[MemberPath])]`.
func (t *TypeInfoImpl) TryDotLookup(b ast.PExpressionOrType, id *ast.PIdnUse) (st.Entity, []resolution.MemberPath, bool) {
	expr, typ := t.ExprOrType(b)
	if expr != nil { // base is an expression
		addrM, addrP, addrOk, nonAddrM, nonAddrP, nonAddrOk := t.TryMethodLikeLookupExpr(expr, id)
		isGoEffAddressable := t.GoEffAddressable(expr)
		isEffAddressable := t.EffAddressable(expr)
		switch {
		case !addrOk && !nonAddrOk:
			rcvTyp := t.ExprType(expr)
			// try to resolve id as struct field
			if m, p, ok := t.TryFieldLookup(rcvTyp, id); ok {
				return m, p, true
			}
			// try to resolve id as adt field or discriminator
			if m, p, ok := t.TryAdtMemberLookup(rcvTyp, id); ok {
				return m, p, true
			}
			return nil, nil, false
		case isEffAddressable && addrOk:
			return addrM, addrP, true
		case !isEffAddressable && nonAddrOk:
			return nonAddrM, nonAddrP, true
		case isGoEffAddressable && addrOk && !nonAddrOk:
			return st.NewErrorMsgEntity(t.Error(id, id.Name+" requires a shared receiver ('share' or '@' annotations might be missing).")), nil, true
		case !isEffAddressable && addrOk:
			return st.NewErrorMsgEntity(t.Error(id, id.Name+" requires the receiver to be effectively addressable, but got "+expr.String()+" instead")), nil, true
		case isEffAddressable && !addrOk && nonAddrOk:
			return st.NewErrorMsgEntity(t.Error(id, id.Name+" expects a non-effectively addressable receiver, but got "+expr.String()+" instead")), nil, true
		}
		util.Violation("unexpected case reached: " + expr.String())
		return nil, nil, false
	}
	// base is a type
	symbolic := t.TypeSymbType(typ)
	switch tt := symbolic.(type) {
	case *st.ImportT:
		return t.TryPackageLookup(frontend.RegularImport{ImportPath: tt.Decl().ImportPath()}, id)
	case *st.DeclaredT:
		if td, ok := tt.Decl().(*ast.PTypeDef); ok {
			switch rhs := td.Right.(type) {
			case *ast.PAdtType:
				ctx := tt.Context().(info.ExternalTypeInfo)
				if m, p, ok := t.AdtConstructorSet().Apply(ctx.SymbType(rhs)).LookupWithPath(id.Name); ok {
					return m, p, true
				}
				return nil, nil, false
			case *ast.PDomainType:
				ctx := tt.Context().(info.ExternalTypeInfo)
				if m, p, ok := t.DomainFunctionSet().Apply(ctx.SymbType(rhs)).LookupWithPath(id.Name); ok {
					return m, p, true
				}
				return nil, nil, false
			}
		}
	}
	if m, p, ok := t.TryMethodLikeLookup(symbolic, id); ok {
		return m, p, true
	}
	return nil, nil, false
}

// TryUnqualifiedPackageLookup mirrors `lazy val tryUnqualifiedPackageLookup: PIdnUse => Entity`.
func (t *TypeInfoImpl) TryUnqualifiedPackageLookupAttr() *sourcebase.CachedAttribute[*ast.PIdnUse, st.Entity] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.memberRes.tryUnqualifiedPackageLookup == nil {
		t.memberRes.tryUnqualifiedPackageLookup = sourcebase.AttrWithName[*ast.PIdnUse]("tryUnqualifiedPackageLookup", func(id *ast.PIdnUse) st.Entity {
			isBuiltinPackage := func(p *ast.PPackage) bool { return p.PackageClause.ID.Name == "builtin" }
			if p, ok := t.TryEnclosingPackage().Apply(id)(); ok {
				if isBuiltinPackage(p) {
					return st.NewUnknownEntity()
				}
				if e, ok := t.TryUnqualifiedBuiltInPackageLookup(id); ok {
					return e
				}
				return t.TryUnqualifiedRegularPackageLookup(id)
			}
			util.Violation("Expected node " + id.String() + " to have a parent of type PPackage, but none found.")
			return nil
		})
	}
	return t.memberRes.tryUnqualifiedPackageLookup
}

// TryUnqualifiedBuiltInPackageLookup mirrors `def tryUnqualifiedBuiltInPackageLookup(id) = tryPackageLookup(BuiltInImport, id).map(_._1)`.
func (t *TypeInfoImpl) TryUnqualifiedBuiltInPackageLookup(id *ast.PIdnUse) (st.Entity, bool) {
	e, _, ok := t.TryPackageLookup(frontend.BuiltInImport{}, id)
	return e, ok
}

// TryUnqualifiedRegularPackageLookup mirrors `def tryUnqualifiedRegularPackageLookup(id)`.
func (t *TypeInfoImpl) TryUnqualifiedRegularPackageLookup(id *ast.PIdnUse) st.Entity {
	// transitiveClosure(id, tree.parent): all transitive parents of id.
	var program *ast.PProgram
	visited := map[ast.PNode]bool{}
	var walk func(ast.PNode)
	walk = func(n ast.PNode) {
		for _, p := range t.tree.Parent().Apply(n) {
			if visited[p] {
				continue
			}
			visited[p] = true
			if program == nil {
				if pp, ok := p.(*ast.PProgram); ok {
					program = pp
				}
			}
			walk(p)
		}
	}
	walk(id)
	if program == nil {
		return st.NewUnknownEntity()
	}
	var results []struct {
		Entity st.Entity
		Path   []resolution.MemberPath
	}
	for _, imp := range program.Imports.Values() {
		if ui, ok := imp.(*ast.PUnqualifiedImport); ok {
			if e, p, ok := t.TryPackageLookup(frontend.RegularImport{ImportPath: ui.ImportPath()}, id); ok {
				results = append(results, struct {
					Entity st.Entity
					Path   []resolution.MemberPath
				}{e, p})
			}
		}
	}
	switch {
	case len(results) == 1:
		return results[0].Entity
	case len(results) > 1:
		return st.NewMultipleEntity()
	}
	return st.NewUnknownEntity()
}

// TryPackageLookup mirrors `def tryPackageLookup(importTarget, id): Option[(Entity, Vector[MemberPath])]`.
func (t *TypeInfoImpl) TryPackageLookup(importTarget frontend.AbstractImport, id *ast.PIdnUse) (st.Entity, []resolution.MemberPath, bool) {
	if _, ok := t.dependentTypeInfo[importTarget]; !ok {
		util.Violation("Expected that package " + t.tree.Root().(*ast.PPackage).Info.ID() + " has access to the type information of package " + importTarget.String())
	}
	foreignTypeChecker := t.dependentTypeInfo[importTarget]
	if m, ok := foreignTypeChecker.ExternalRegular(id); ok {
		return m, []resolution.MemberPath{}, true
	}
	return nil, nil, false
}

