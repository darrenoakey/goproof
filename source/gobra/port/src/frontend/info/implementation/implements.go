// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/Implements.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl. The trait's two `private var` sets are the only mutable
// state and live on the hub as implementsState.
package implementation

import (
	"fmt"
	"slices"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	"gobra-direct/frontend/info"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/info/implementation/resolution"
)

// implementsSet compares both components with Scala case-class equality rather
// than with rendering or Go pointer identity.
type implementsSet []info.ImplementsPair

func (s *implementsSet) add(typ st.Type, itf *st.InterfaceT) {
	for _, pair := range *s {
		if scalaTypeEquals(pair.Itf, itf) && scalaTypeEquals(pair.Typ, typ) {
			return
		}
	}
	*s = append(*s, info.ImplementsPair{Typ: typ, Itf: itf})
}

type implementsState struct {
	required   implementsSet
	guaranteed implementsSet
}

// Implements mirrors `def implements(l, r): PropertyResult`.
func (t *TypeInfoImpl) Implements(l, r st.Type) property.PropertyResult {
	if itf, ok := t.UnderlyingType().Apply(r).(*st.InterfaceT); ok {
		valid := t.SyntaxImplements(l, r)
		if valid.Holds() && l != st.NilType && !itf.IsEmpty() {
			t.implMu.Lock()
			t.impl.required.add(l, itf)
			t.implMu.Unlock()
		}
		return valid
	}
	return property.ErrorProp(nil)
}

// LocalRequiredImplements mirrors `def localRequiredImplements: Set[(Type, InterfaceT)]`.
func (t *TypeInfoImpl) LocalRequiredImplements() []info.ImplementsPair {
	t.implMu.Lock()
	defer t.implMu.Unlock()
	return slices.Clone(t.impl.required)
}

// LocalGuaranteedImplements mirrors `def localGuaranteedImplements`.
func (t *TypeInfoImpl) LocalGuaranteedImplements() []info.ImplementsPair {
	t.implMu.Lock()
	defer t.implMu.Unlock()
	return slices.Clone(t.impl.guaranteed)
}

// AddDemandedImplements mirrors `def addDemandedImplements(subT, superT)`.
func (t *TypeInfoImpl) AddDemandedImplements(subT, superT st.Type) {
	if itf, ok := t.UnderlyingType().Apply(superT).(*st.InterfaceT); ok && !itf.IsEmpty() && subT != st.NilType {
		t.implMu.Lock()
		t.impl.required.add(subT, itf)
		t.implMu.Unlock()
	}
}

// AddDemandedEmbeddedInterfaceImplements mirrors `def addDemandedEmbeddedInterfaceImplements(itf)`.
func (t *TypeInfoImpl) AddDemandedEmbeddedInterfaceImplements(itf *st.InterfaceT) {
	for _, x := range itf.Decl().Embedded.Values() {
		// interface implements its embedded types
		if p, ok := t.Resolve(x.Typ); ok {
			if nt, ok := p.(*ap.NamedType); ok {
				if snt, ok := nt.Symb.(*st.NamedType); ok {
					if td, ok := snt.TypeDecl().(*ast.PTypeDef); ok {
						if int0, ok := td.Right.(*ast.PInterfaceType); ok {
							context := snt.Context().(info.ExternalTypeInfo)
							switch embeddedItfT := context.SymbType(int0).(type) {
							case *st.InterfaceT:
								t.implMu.Lock()
								t.impl.guaranteed.add(itf, embeddedItfT)
								t.implMu.Unlock()
							}
						}
					}
				}
			}
		}
	}
}

// InterfaceImplementations groups the union of the two sets by structural
// interface equality. The Go map exposes one representative per equality
// class for iteration; map lookups themselves still use Go key equality.
func (t *TypeInfoImpl) InterfaceImplementations() map[*st.InterfaceT]map[st.Type]struct{} {
	t.implMu.Lock()
	required, guaranteed := slices.Clone(t.impl.required), slices.Clone(t.impl.guaranteed)
	t.implMu.Unlock()

	out := map[*st.InterfaceT]map[st.Type]struct{}{}
	for _, pairs := range []implementsSet{required, guaranteed} {
		for _, pair := range pairs {
			// Reuse an existing structural representative before creating a group.
			members := out[pair.Itf]
			if members == nil {
				for itf, group := range out {
					if scalaTypeEquals(itf, pair.Itf) {
						members = group
						break
					}
				}
			}
			if members == nil {
				members = map[st.Type]struct{}{}
				out[pair.Itf] = members
			}

			found := false
			for typ := range members {
				if scalaTypeEquals(typ, pair.Typ) {
					found = true
					break
				}
			}
			if !found {
				members[pair.Typ] = struct{}{}
			}
		}
	}
	return out
}

// SyntaxImplements mirrors `def syntaxImplements(l, r): PropertyResult`.
func (t *TypeInfoImpl) SyntaxImplements(l, r st.Type) property.PropertyResult {
	ur := t.UnderlyingType().Apply(r)
	if _, isItf := ur.(*st.InterfaceT); !isItf {
		return property.FailedProp(func() string { return fmt.Sprintf("%v is not an interface", r) }, true)
	}
	if l == st.NilType {
		return property.SuccessProp()
	}
	res := t.SupportedSortForInterfaces(l)
	itfMemberSet := t.MemberSet(r)
	implMemberSet := t.MemberSet(l)
	counterReasons := resolution.Collect(itfMemberSet, func(name string, itfMember st.TypeMember) (string, bool) {
		if _, isMPPred := itfMember.(*st.MPredicateSpec); isMPPred {
			return "", false // an implementing type does not have to implement all predicates
		}
		implMember, has := implMemberSet.Lookup(name)
		if !has {
			return fmt.Sprintf("%v has no member with name %s", l, name), true
		}
		if !t.IdenticalTypes().Apply(typePair{t.MemberType(itfMember), t.MemberType(implMember)}) {
			return "The member " + name + " has a different signature for implementation and interface", true
		}
		if implMember.Ghost() != itfMember.Ghost() {
			return "For member " + name + ", the 'ghost' declaration for implementation and interface does not match", true
		}
		implM, li := implMember.(st.Method)
		itfM, ri := itfMember.(st.Method)
		if li && ri {
			if implM.IsPure() != itfM.IsPure() {
				return "For member " + name + ", the 'pure' annotation for implementation and interface does not match", true
			}
			if itfM.IsAtomic() && !implM.IsAtomic() {
				return "The implementation of atomic method " + name + " is not marked as atomic", true
			}
		}
		return "", false
	})
	// Scala's Map order is unspecified but stable; Go's map order is random, so fix it here.
	slices.Sort(counterReasons)
	return res.And(property.FailedPropFromMessages(counterReasons))
}

// SupportedSortForInterfaces mirrors `def supportedSortForInterfaces(t)`.
func (t *TypeInfoImpl) SupportedSortForInterfaces(typ st.Type) property.PropertyResult {
	return property.FailedProp(func() string { return fmt.Sprintf("The type %v is not supported for interface", typ) }, !t.isIdentityPreservingType(typ, nil))
}

// isIdentityPreservingType mirrors `private def isIdentityPreservingType(t, encounteredTypes = Set.empty)`.
func (t *TypeInfoImpl) isIdentityPreservingType(typ st.Type, encountered []st.Type) bool {
	if slices.ContainsFunc(encountered, func(prev st.Type) bool { return scalaTypeEquals(prev, typ) }) {
		return true
	}
	next := append(encountered, typ)
	go_ := func(subT st.Type) bool { return t.isIdentityPreservingType(subT, next) }
	underlying := t.UnderlyingType().Apply(typ)
	switch underlying {
	case st.NilType, st.BooleanT, st.StringT:
		return true
	}
	switch ut := underlying.(type) {
	case *st.IntT, st.PointerT:
		return true
	case *st.StructT:
		for _, e := range ut.Clauses().Entries() {
			if e.Clause.IsGhost() || !go_(e.Clause.Typ()) {
				return false
			}
		}
		return true
	case *st.ArrayT:
		return go_(ut.Elem())
	case *st.SliceT:
		return true
	case *st.MapT:
		return true
	case *st.OptionT:
		return go_(ut.Elem())
	case *st.AdtT:
		for _, c := range ut.Clauses() {
			for _, f := range c.Fields() {
				if !go_(f.Type) {
					return false
				}
			}
		}
		return true
	case *st.DomainT:
		var inAndOutParams []ast.PParameter
		for _, f := range ut.Decl().Funcs.Values() {
			inAndOutParams = append(inAndOutParams, f.Args.Values()...)
			if f.Result != nil {
				inAndOutParams = append(inAndOutParams, f.Result.Outs.Values()...)
			}
		}
		context := ut.Context().(info.ExternalTypeInfo)
		for _, param := range inAndOutParams {
			pt := context.TypOfMisc(param)
			if scalaTypeEquals(pt, ut) {
				continue // ignore the domain itself
			}
			if !go_(pt) {
				return false
			}
		}
		return true
	case st.GhostCollectionType:
		return go_(ut.Elem())
	case *st.InterfaceT:
		return true
	}
	return false
}
