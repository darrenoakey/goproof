// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/cfg/Edge.scala

package silver

import "gobra-direct/viper/rt"

// KindValue is Kind.Value.
type KindValue = *rt.EnumValue

// The enumeration used to indicate the kind of an edge. An edge is either a
// normal edge, an edge that enters a loop, or an edge that leaves a loop.
type KindT struct {
	rt.Enumeration
 sourceKind *sourceCfgKindOwner
 sourceNativeKind bool
	normal, in, out, unknown KindValue
}

var Kind = newKindT()

func newKindT() *KindT {
	x := &KindT{}
	x.normal = x.Enumeration.NewValue("normal")
	x.in = x.Enumeration.NewValue("in")
	x.out = x.Enumeration.NewValue("out")
	x.unknown = x.Enumeration.NewValue("unknown")
	return x
}

func (x *KindT) Normal() KindValue  { x.requireOrdinaryCfgKind();return x.normal }
func (x *KindT) In() KindValue      { x.requireOrdinaryCfgKind();return x.in }
func (x *KindT) Out() KindValue     { x.requireOrdinaryCfgKind();return x.out }
func (x *KindT) Unknown() KindValue { x.requireOrdinaryCfgKind();return x.unknown }

// An edge of a control flow graph.
//
// @tparam S The type of the statements.
// @tparam E The type of the expressions.
type Edge[S, E any] interface {
	Is_Edge()
	// Returns the basic block at the source of the edge.
	//
	// @return The basic block at the source of the edge.
	Source() Block[S, E]
	// Returns the basic block at the target of the edge.
	//
	// @return The basic block at the target of the edge.
	Target() Block[S, E]
	// Returns the kind of the edge.
	//
	// @return The kind of the edge.
	Kind() KindValue
	// Returns true if the edge is entering a loop.
	//
	// @return True if the edge is entering a loop.
	IsIn() bool
	// Returns true if the edge is leaving a loop.
	//
	// @return True if the edge is leaving a loop.
	IsOut() bool
}

// An unconditional edge of a control flow graph.
//
// @param source The basic block at the source of the edge.
// @param target The basic block at the target of the edge.
// @param kind   The kind of the edge.
// @tparam S The type of the statements.
// @tparam E The type of the expressions.
type UnconditionalEdge[S, E any] struct {
	source Block[S, E]
	target Block[S, E]
	kind   KindValue
}

func NewUnconditionalEdge[S, E any](source Block[S, E], target Block[S, E], kind KindValue) *UnconditionalEdge[S, E] {
	return &UnconditionalEdge[S, E]{source: source, target: target, kind: kind}
}

func (*UnconditionalEdge[S, E]) Is_Edge()              {}
func (x *UnconditionalEdge[S, E]) Source() Block[S, E] { return x.source }
func (x *UnconditionalEdge[S, E]) Target() Block[S, E] { return x.target }
func (x *UnconditionalEdge[S, E]) Kind() KindValue     { return x.kind }
func (x *UnconditionalEdge[S, E]) IsIn() bool          { return x.kind == Kind.In() }
func (x *UnconditionalEdge[S, E]) IsOut() bool         { return x.kind == Kind.Out() }
func (*UnconditionalEdge[S, E]) ProductPrefix() string { return "UnconditionalEdge" }
func (x *UnconditionalEdge[S, E]) ProductElements() []any {
	return []any{x.source, x.target, x.kind}
}

// A conditional edge of a control flow graph.
//
// @param condition The condition associated with the edge.
// @param source    The basic block at the source of the edge.
// @param target    The basic block at the target of the edge.
// @param kind      The kind of the edge.
// @tparam S The type of the statements.
// @tparam E The type of the expressions.
type ConditionalEdge[S, E any] struct {
	condition E
	source    Block[S, E]
	target    Block[S, E]
	kind      KindValue
}

func NewConditionalEdge[S, E any](condition E, source Block[S, E], target Block[S, E], kind KindValue) *ConditionalEdge[S, E] {
	return &ConditionalEdge[S, E]{condition: condition, source: source, target: target, kind: kind}
}

func (*ConditionalEdge[S, E]) Is_Edge()              {}
func (x *ConditionalEdge[S, E]) Condition() E        { return x.condition }
func (x *ConditionalEdge[S, E]) Source() Block[S, E] { return x.source }
func (x *ConditionalEdge[S, E]) Target() Block[S, E] { return x.target }
func (x *ConditionalEdge[S, E]) Kind() KindValue     { return x.kind }
func (x *ConditionalEdge[S, E]) IsIn() bool          { return x.kind == Kind.In() }
func (x *ConditionalEdge[S, E]) IsOut() bool         { return x.kind == Kind.Out() }
func (*ConditionalEdge[S, E]) ProductPrefix() string { return "ConditionalEdge" }
func (x *ConditionalEdge[S, E]) ProductElements() []any {
	return []any{x.condition, x.source, x.target, x.kind}
}
