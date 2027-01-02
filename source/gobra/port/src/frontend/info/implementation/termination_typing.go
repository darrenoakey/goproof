// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/TerminationTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Shared termination-measure checks used by member and loop well-definedness.
package implementation

import (
	"slices"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

func (t *TypeInfoImpl) isConditional(measure ast.PTerminationMeasure) bool {
	switch m := measure.(type) {
	case *ast.PTupleTerminationMeasure:
		return m.Cond.IsDefined()
	case *ast.PWildcardMeasure:
		return m.Cond.IsDefined()
	default:
		return false
	}
}

// guaranteedTerminationErrors reports missing or conditional measures exactly as the source trait does.
func (t *TypeInfoImpl) guaranteedTerminationErrors(n ast.PNode, measures []ast.PTerminationMeasure, mustTerminateMsg string) []sourcebase.Message {
	out := sourcebase.ErrorMessage(n, mustTerminateMsg+", but no termination measure was found.", len(measures) == 0)
	for _, measure := range measures {
		out = append(out, sourcebase.ErrorMessage(measure, mustTerminateMsg+", but Gobra does currently not support conditional termination measures to establish termination.", t.isConditional(measure))...)
	}
	return out
}

// hasSameMeasureType first maps every tuple through typ, then checks each
// tuple vector against the first using source Type.equals, not Go object
// storage equality or the semantic IdenticalTypes relation.
func (t *TypeInfoImpl) hasSameMeasureType(measures []ast.PTerminationMeasure) bool {
	var tupleTypes [][]st.Type
	for _, measure := range measures {
		if tuple, ok := measure.(*ast.PTupleTerminationMeasure); ok {
			types := make([]st.Type, 0, tuple.Tuple.Len())
			for _, expr := range tuple.Tuple.Values() {
				types = append(types, t.ExprType(expr))
			}
			tupleTypes = append(tupleTypes, types)
		}
	}
	// The first source vector equals itself by reference. All remaining
	// vectors compare candidate elements to the first in source order.
	for i := 1; i < len(tupleTypes); i++ {
		if !slices.EqualFunc(tupleTypes[i], tupleTypes[0], scalaTypeEquals) {
			return false
		}
	}
	return true
}

func (t *TypeInfoImpl) wellDefTerminationMeasure(measure ast.PTerminationMeasure) []sourcebase.Message {
	switch m := measure.(type) {
	case *ast.PTupleTerminationMeasure:
		var out []sourcebase.Message
		for _, expr := range m.Tuple.Values() {
			out = append(out, t.ComparableType().Errors(t.ExprType(expr), expr)...)
			out = append(out, t.isWeaklyPureExpr(expr)...)
		}
		if m.Cond.IsDefined() {
			out = append(out, t.assignableToSpec(m.Cond.Get())...)
			out = append(out, t.isPureExpr(m.Cond.Get())...)
		}
		return out
	case *ast.PWildcardMeasure:
		if !m.Cond.IsDefined() {
			return nil
		}
		return append(t.assignableToSpec(m.Cond.Get()), t.isPureExpr(m.Cond.Get())...)
	default:
		return nil
	}
}
