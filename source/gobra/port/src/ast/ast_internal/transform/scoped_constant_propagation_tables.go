// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// ConstantPropagation.scala:29-39. Dormant actual source table construction,
// conditional on the typed LookupTable source constructor. Exact source
// propagate producer is supplied by scopedConstantPropagation; the ordinary
// native-map path is not selected here.
package transform

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/viper/deps/scalachamp"
)

// These are the concrete source values of the five typed table Maps.
// Refuse typed-nil/unsupported Go carrier values, without reflection or a
// fabricated source rewrite. The actual rewrite producer still supplies
// the corresponding non-null source result.
func scopedPropagationMapMember(v in.Node) bool {
	switch x := v.(type) {
	case *in.Method:
		return x != nil
	case *in.PureMethod:
		return x != nil
	case *in.BuiltInMethod:
		return x != nil
	case *in.Function:
		return x != nil
	case *in.PureFunction:
		return x != nil
	case *in.BuiltInFunction:
		return x != nil
	case *in.MPredicate:
		return x != nil
	case *in.BuiltInMPredicate:
		return x != nil
	case *in.FPredicate:
		return x != nil
	case *in.BuiltInFPredicate:
		return x != nil
	case *in.FunctionLit:
		return x != nil
	case *in.PureFunctionLit:
		return x != nil
	default:
		return false
	}
}

// Same source generic propagate[T <: Node] invocation, constrained to the
// concrete source value carrier of the Map. The actual propagate producer
// returns its admitted non-null source AST object or technical unknown;
// this helper does not independently rewrite any Node.
func scopedPropagateMapValue[V in.Node](propagate func(in.Node) (in.Node, bool)) func(V) (V, bool) {
	return func(value V) (V, bool) {
		var zero V
		if !scopedPropagationMapMember(value) {
			return zero, false
		}
		mapped, known := propagate(value)
		if !known || !scopedPropagationMapMember(mapped) {
			return zero, false
		}
		result, known := mapped.(V)
		if !known {
			return zero, false
		}
		return result, true
	}
}

// Source ConstantPropagation's new LookupTable arguments in declaration
// order. DefinedTypes, directMemberProxies, directInterfaceImplementations and
// aliases retain the original immutable carriers. Each of the five view
// evaluations runs propagate independently, including any shared object (the
// later source members.map is deliberately not deduplicated with these calls).
// The actual typed table getter must already be selected by the owner.
func scopedConstantPropagationTable(old *in.LookupTable, propagate func(in.Node) (in.Node, bool)) (*in.LookupTable, bool) {
	fields, known := old.ScopedSourceFields()
	if !known || propagate == nil {
		return nil, false
	}
	fields.Methods, known = scalachamp.MapValuesViewToMap(fields.Methods, scopedPropagateMapValue[in.MethodLikeMember](propagate))
	if !known {
		return nil, false
	}
	fields.Functions, known = scalachamp.MapValuesViewToMap(fields.Functions, scopedPropagateMapValue[in.FunctionLikeMember](propagate))
	if !known {
		return nil, false
	}
	fields.MPredicates, known = scalachamp.MapValuesViewToMap(fields.MPredicates, scopedPropagateMapValue[in.MPredicateLikeMember](propagate))
	if !known {
		return nil, false
	}
	fields.FPredicates, known = scalachamp.MapValuesViewToMap(fields.FPredicates, scopedPropagateMapValue[in.FPredicateLikeMember](propagate))
	if !known {
		return nil, false
	}
	fields.FuncLiterals, known = scalachamp.MapValuesViewToMap(fields.FuncLiterals, scopedPropagateMapValue[in.FunctionLitLike](propagate))
	if !known {
		return nil, false
	}
	return in.NewScopedSourceLookupTable(fields), true
}
