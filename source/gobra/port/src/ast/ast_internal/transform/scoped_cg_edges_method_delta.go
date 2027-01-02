// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// CGEdgesTerminationTransform.scala:27-29,142-144,229-233,254.
// Dormant actual typed definedMethodsDelta source operations; full actual
// member Set equality/hash/Seq.diff, receiver traversal, copy/rewriting and
// LookupTable.merge remain prerequisites. No native string map fallback.
package transform

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/viper/deps/scalachamp"
)

// Source var definedMethodsDelta: Map[MethodProxy,MethodLikeMember] = Map.empty.
// Reuse the actual table's admitted key/value laws, not the old map's entries
// or concrete CHAMP factory. This delta is a separate immutable source map.
func scopedCGEdgesEmptyMethodDelta(table *in.LookupTable) (in.SourceMethodMap, bool) {
	fields, known := table.ScopedSourceFields()
	if !known {
		return in.SourceMethodMap{}, false
	}
	return scalachamp.SmallMapEmptyWithSameOps(fields.Methods)
}

// Source impure method delta update after the actual methodsToRemove and
// methodsToAdd updates. The typed proxy object is the original source key,
// not a projected name. This is immutable Map.updated, not MapBuilder.add.
func scopedCGEdgesImpureMethodDelta(delta in.SourceMethodMap, proxy *in.MethodProxy, newMember *in.Method) (in.SourceMethodMap, bool) {
	if !delta.Valid() || proxy == nil || newMember == nil {
		return in.SourceMethodMap{}, false
	}
	// Compact Map.updated may not demand a key hash. Validate this closed,
	// pure source proxy domain even for Map0-4 without using it as identity.
	if _, known := in.ScopedSourceInternalProxyHash(proxy); !known {
		return in.SourceMethodMap{}, false
	}
	return delta.Updated(proxy, newMember)
}

// Source pure method delta updates after the actual methodsToRemove and
// methodsToAdd updates: fallbackProxy -> fallbackFunction first, then
// proxy -> transformedM. Both are already constructed actual source nodes;
// the caller must hold its exact source-derived objects. A technical
// refusal publishes no partially prepared result. No source table merge
// is supplied here; the actual LookupTable owner will consume the delta.
func scopedCGEdgesPureMethodDelta(delta in.SourceMethodMap,
	fallbackProxy *in.MethodProxy, fallbackFunction *in.PureMethod,
	proxy *in.MethodProxy, transformedM *in.PureMethod) (in.SourceMethodMap, bool) {
	if !delta.Valid() || fallbackProxy == nil || fallbackFunction == nil {
		return in.SourceMethodMap{}, false
	}
	if _, known := in.ScopedSourceInternalProxyHash(fallbackProxy); !known {
		return in.SourceMethodMap{}, false
	}
	updated, known := delta.Updated(fallbackProxy, fallbackFunction)
	if !known || proxy == nil || transformedM == nil {
		return in.SourceMethodMap{}, false
	}
	if _, known := in.ScopedSourceInternalProxyHash(proxy); !known {
		return in.SourceMethodMap{}, false
	}
	return updated.Updated(proxy, transformedM)
}

// Actual final source table argument, CGEdgesTerminationTransform.scala:254:
// p.table.merge(new in.LookupTable(definedMethods = definedMethodsDelta)).
// The other eight default source Maps are EMPTY, not old table copies.
// Reuse only their exact canonical typed law pointers, so source Map.++
// can operate without rebuilding, rehashing or weakening its identity law.
// The actual transform method Set/diff and replacement producers remain
// separate; this function accepts their exact already-produced delta.
func scopedCGEdgesMergeMethodDelta(table *in.LookupTable,delta in.SourceMethodMap)(*in.LookupTable,bool){
    old,known:=table.ScopedSourceFields()
    if !known||!delta.Valid(){return nil,false}
    var fields in.ScopedSourceLookupTableFields
    fields.DefinedTypes,known=scalachamp.SmallMapEmptyWithSameOps(old.DefinedTypes)
    if !known{return nil,false}
    fields.Methods=delta
    fields.Functions,known=scalachamp.SmallMapEmptyWithSameOps(old.Functions)
    if !known{return nil,false}
    fields.MPredicates,known=scalachamp.SmallMapEmptyWithSameOps(old.MPredicates)
    if !known{return nil,false}
    fields.FPredicates,known=scalachamp.SmallMapEmptyWithSameOps(old.FPredicates)
    if !known{return nil,false}
    fields.FuncLiterals,known=scalachamp.SmallMapEmptyWithSameOps(old.FuncLiterals)
    if !known{return nil,false}
    fields.MemberProxies,known=scalachamp.SmallMapEmptyWithSameOps(old.MemberProxies)
    if !known{return nil,false}
    fields.InterfaceImplementations,known=scalachamp.SmallMapEmptyWithSameOps(old.InterfaceImplementations)
    if !known{return nil,false}
    fields.ProofAliases,known=scalachamp.SmallMapEmptyWithSameOps(old.ProofAliases)
    if !known{return nil,false}
    // Original constructor creates a fresh owner even for empty delta;
    // Merge retains the source Map.concat semantics and creates its own
    // fresh transitive lazy cache, not the old table's successful pair.
    return table.Merge(in.NewScopedSourceLookupTable(fields)),true
}
