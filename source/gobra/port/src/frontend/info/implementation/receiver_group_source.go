// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: MemberResolution.scala receiverMethodSetMap and receiverPredicateSetMap
// (baa53cceb32035d0edf36bad9f132a92a16d8d06, lines 27-42, 151-159, 180-185).
// This is dormant source preparation. The receiver-map owner must provide its
// actual Scala-equivalent groupBy builder and request-owned attribution before
// these helpers are called. They do not acquire a lazy publication lock.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/viper/rt"
)

// receiverGroupInsert receives each original typed key immediately after the
// source groupBy discriminator is evaluated. The builder must perform
// mutable.Map.getOrElseUpdate(key, newSpecificBuilder) and append that member
// before returning. It must not defer/reorder a key lookup, compare renderings,
// or recompute the discriminator.
type receiverGroupInsert[M st.TypeMember] func(st.Type, M)

// gatherReceiverMethods preserves the two strict Vector phases: collect all
// cached MethodImpl entities first, then group by each member's receiver type.
// An early insertion failure must not evaluate a later receiver's type.
func (t *TypeInfoImpl) gatherReceiverMethods(insert receiverGroupInsert[*st.MethodImpl]) {
	root := t.tree.Root().(*ast.PPackage)
	var methods []*st.MethodImpl
	for _, member := range root.Declarations().Values() {
		switch m := member.(type) {
		case *ast.PMethodDecl:
			methods = append(methods, rt.As[*st.MethodImpl](t.DefEntity().Apply(m.Id)))
		case *ast.PExplicitGhostMember:
			if method, ok := m.Actual.(*ast.PMethodDecl); ok {
				methods = append(methods, rt.As[*st.MethodImpl](t.DefEntity().Apply(method.Id)))
			}
		}
	}
	for _, method := range methods {
		key := t.MiscType(method.Decl.Receiver)
		insert(key, method)
	}
}

// gatherReceiverPredicates is the corresponding independent lazy value's
// source computation. It selects only PMPredicateDecl, not ghost wrappers.
func (t *TypeInfoImpl) gatherReceiverPredicates(insert receiverGroupInsert[*st.MPredicateImpl]) {
	root := t.tree.Root().(*ast.PPackage)
	var predicates []*st.MPredicateImpl
	for _, member := range root.Declarations().Values() {
		if m, ok := member.(*ast.PMPredicateDecl); ok {
			predicates = append(predicates, rt.As[*st.MPredicateImpl](t.DefEntity().Apply(m.Id)))
		}
	}
	for _, predicate := range predicates {
		key := t.MiscType(predicate.Decl.Receiver)
		insert(key, predicate)
	}
}

// receiverGroupMemberSet is the callback to immutable.HashMap.transform after
// groupBy has consumed its mutable builder's iteration into an immutable
// HashMap. Invoke it in that map's actual node traversal order; neither source
// encounter order nor a Go map's iteration order is a substitute.
func receiverGroupMemberSet[M st.TypeMember](_ st.Type, group []M) *resolution.AdvancedMemberSet[st.TypeMember] {
	members := make([]st.TypeMember, len(group))
	for i, member := range group {
		members[i] = member
	}
	return resolution.AdvancedMemberSetInit[st.TypeMember](members)
}

// receiverMapLookup must use the original typed key equality and hash semantics
// of the immutable HashMap, and must distinguish a missing member set from a
// present one. No receiver key normalization is performed here.
type receiverMapLookup func(st.Type) (*resolution.AdvancedMemberSet[st.TypeMember], bool)

// receiverMapGetOrElseEmpty is the original by-name empty branch, shared by the
// method and predicate set lookup before unioning the respective builtin set.
func receiverMapGetOrElseEmpty(lookup receiverMapLookup, recv st.Type) *resolution.AdvancedMemberSet[st.TypeMember] {
	if set, found := lookup(recv); found {
		return set
	}
	return resolution.AdvancedMemberSetEmpty[st.TypeMember]()
}
