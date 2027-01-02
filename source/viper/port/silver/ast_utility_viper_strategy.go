// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/ViperStrategy.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// Viper specific Wrapper for the rewriting Strategies
// Provides automatic back transformations for Node rewrites
//
// @param p Partial function to perform rewritings
// @tparam C Type of context
type ViperStrategy[C Context[Node]] struct{ StrategyBase[Node, C] }

func NewViperStrategy[C Context[Node]](p rt.PF[rt.Tuple2[Node, C], rt.Tuple2[Node, C]]) *ViperStrategy[C] {
	x := &ViperStrategy[C]{}
	x.InitSelf(x)
	x.InitStrategy(p)
	return x
}

func (*ViperStrategy[C]) PreserveMetaData(old Node, now Node, directlyRewritten bool) Node {
	return ViperStrategyObj.PreserveMetaData(old, now, directlyRewritten)
}

// Viper specific Wrapper for Regex Strategies
// Provides automatic back transformations for Node to Node rewrites
//
// @param a The automaton generated from the regular expression
// @param p PartialFunction that describes rewriting
// @param d Default context
// @tparam C Type of context
type ViperRegexStrategy[C any] struct{ RegexStrategyBase[Node, C] }

func NewViperRegexStrategy[C any](a *TRegexAutomaton, p rt.PF[rt.Tuple2[Node, *RegexContext[Node, C]], rt.Tuple2[Node, *RegexContext[Node, C]]], d *PartialContextR[Node, C]) *ViperRegexStrategy[C] {
	x := &ViperRegexStrategy[C]{}
	x.InitSelf(x)
	x.InitRegexStrategy(a, p, d)
	return x
}

func (*ViperRegexStrategy[C]) PreserveMetaData(old Node, now Node, directlyRewritten bool) Node {
	return ViperStrategyObj.PreserveMetaData(old, now, directlyRewritten)
}

type SlimViperRegexStrategy[C any] struct{ SlimRegexStrategyBase[Node] }

func NewSlimViperRegexStrategy[C any](a *TRegexAutomaton, p rt.PF[Node, Node]) *SlimViperRegexStrategy[C] {
	x := &SlimViperRegexStrategy[C]{}
	x.InitSelf(x)
	x.InitSlimRegexStrategy(a, p)
	return x
}

func (*SlimViperRegexStrategy[C]) PreserveMetaData(old Node, now Node, directlyRewritten bool) Node {
	return ViperStrategyObj.PreserveMetaData(old, now, directlyRewritten)
}

type ViperRegexBuilder[C any] struct{ TreeRegexBuilderBase[Node, C] }

func NewViperRegexBuilder[C any](acc func(C, C) C, comp func(C, C) C, dflt C) *ViperRegexBuilder[C] {
	x := &ViperRegexBuilder[C]{TreeRegexBuilderBase[Node, C]{accumulator: acc, combinator: comp, default_: dflt}}
	x.InitSelf(x)
	return x
}

// Generates a TreeRegexBuilderWithMatch by adding the matching part to the mix
//
// @param m Regular expression
// @return TregexBuilderWithMatch that contains regex `f`
func (x *ViperRegexBuilder[C]) AndGt(m Match) TreeRegexBuilderWithMatch[Node, C] {
	return NewViperRegexBuilderWithMatch(x, m)
}

type ViperRegexBuilderWithMatch[C any] struct {
	TreeRegexBuilderWithMatchBase[Node, C]
	v *ViperRegexBuilder[C]
	m Match
}

func NewViperRegexBuilderWithMatch[C any](v *ViperRegexBuilder[C], m Match) *ViperRegexBuilderWithMatch[C] {
	return &ViperRegexBuilderWithMatch[C]{TreeRegexBuilderWithMatchBase[Node, C]{v, m}, v, m}
}

func (x *ViperRegexBuilderWithMatch[C]) OrMinusGt(p rt.PF[rt.Tuple2[Node, *RegexContext[Node, C]], rt.Tuple2[Node, *RegexContext[Node, C]]]) RegexStrategy[Node, C] {
	return NewViperRegexStrategy(x.m.CreateAutomaton(), p, NewPartialContextR[Node](x.v.Default(), x.v.Accumulator(), x.v.Combinator()))
}

type SlimViperRegexBuilder struct{ _ byte }

func NewSlimViperRegexBuilder() *SlimViperRegexBuilder { return &SlimViperRegexBuilder{} }

func (*SlimViperRegexBuilder) AndGt(m Match) *SlimViperRegexBuilderWithMatch {
	return NewSlimViperRegexBuilderWithMatch(m)
}

type SlimViperRegexBuilderWithMatch struct{ regex Match }

func NewSlimViperRegexBuilderWithMatch(regex Match) *SlimViperRegexBuilderWithMatch {
	return &SlimViperRegexBuilderWithMatch{regex}
}

func (x *SlimViperRegexBuilderWithMatch) OrMinusGt(p rt.PF[Node, Node]) *SlimViperRegexStrategy[Node] {
	return NewSlimViperRegexStrategy[Node](x.regex.CreateAutomaton(), p)
}

// Factory for standard rewriting configurations
type ViperStrategyObjT struct{ _ byte }

var ViperStrategyObj = &ViperStrategyObjT{}

func (*ViperStrategyObjT) SlimRegex(m Match, p rt.PF[Node, Node]) *SlimViperRegexStrategy[Node] {
	return NewSlimViperRegexBuilder().AndGt(m).OrMinusGt(p)
}

func (*ViperStrategyObjT) Regex[C any](m Match, p rt.PF[rt.Tuple2[Node, *RegexContext[Node, C]], rt.Tuple2[Node, *RegexContext[Node, C]]], default_ C, acc func(C, C) C, comb func(C, C) C) RegexStrategy[Node, C] {
	return NewViperRegexBuilder(acc, comb, default_).AndGt(m).OrMinusGt(p)
}

// Strategy without context
//
// @param p Partial function to perform rewriting
// @param t Traversion mode
// @return ViperStrategy
func (*ViperStrategyObjT) Slim(p rt.PF[Node, Node], t *rt.EnumValue) Strategy[Node, SimpleContext[Node]] {
	return NewViperStrategy(NewAddArtificialContext(p).lift).DefaultContext(NewNoContext[Node]()).Traverse(t)
}

// Strategy with context about ancestors and siblings
//
// @param p Partial function to perform rewriting
// @param t Traversion mode
// @return ViperStrategy
func (*ViperStrategyObjT) Ancestor(p rt.PF[rt.Tuple2[Node, ContextA[Node]], rt.Tuple2[Node, ContextA[Node]]], t *rt.EnumValue) Strategy[Node, ContextA[Node]] {
	return NewViperStrategy(p).DefaultContext(NewPartialContextA[Node](nil)).Traverse(t)
}

// Strategy with context about ancestors, siblings and custom context
//
// @param p          Partial function to perform rewriting
// @param default    Default context
// @param t          Traversion mode
// @tparam C Type of custom context
// @return ViperStrategy
//
// AS: NOTE: Its static type is a Strategy, not a ViperStrategy. It would be good practice to annotate the static types on such functions, to avoid typing surprises
func (*ViperStrategyObjT) Context[C any](p rt.PF[rt.Tuple2[Node, *ContextC[Node, C]], rt.Tuple2[Node, *ContextC[Node, C]]], default_ C, t *rt.EnumValue) Strategy[Node, *ContextC[Node, C]] {
	return NewViperStrategy(p).DefaultContext(NewPartialContextC[Node](default_, nil)).Traverse(t)
}

// Strategy with (only) custom context
//
// @param p          Partial function to perform rewriting
// @param initialContext    Default context
// @param t          Traversion mode
// @tparam C Type of custom context
// @return ViperStrategy
//
// AS: NOTE: Its static type is a Strategy, not a ViperStrategy. It would be good practice to annotate the static types on such functions, to avoid typing surprises
func (*ViperStrategyObjT) CustomContext[C any](p rt.PF[rt.Tuple2[Node, C], rt.Tuple2[Node, C]], initialContext C, t *rt.EnumValue) Strategy[Node, *ContextCustom[Node, C]] {
	// rewrite partial function taking context with parent access etc. to one just taking the custom context
	return NewViperStrategy(strategyCustomContextRule(p)).DefaultContext(NewPartialContextCC[Node](initialContext)).Traverse(t)
}

// Function for automatic Error back transformation of nodes and conservation of metadata
func (*ViperStrategyObjT) PreserveMetaData(old Node, now Node, directlyRewritten bool) Node {
	n, ok := old.(ErrorNode)
	if !ok {
		return now
	}
	oldMetaData := old.GetPrettyMetadata()
	newMetaData := now.GetPrettyMetadata()

	/* TODO: This seems like a special case, not sure if makes sense to watch out for it here */
	if rt.Equal(newMetaData.F1, NoPosition) && rt.Equal(newMetaData.F2, NoInfo) && rt.Equal(newMetaData.F3, NoTrafos) {
		newMetaData = rt.T3(oldMetaData.F1, oldMetaData.F2, oldMetaData.F3)
	}

	/* Only duplicate if old and new are actually different */
	if rt.Same(old, now) {
		return now
	}
	/* If a node (with children) wasn't transformed itself, but was duplicated because its
	 * children were transformed, then that parent node should not get an error
	 * back-transformation from new to old.
	 * Consider the parent node `0 < x` and a user-provided transformation that replaces `x`
	 * with `foo(y)` and that adds a custom error transformation to `foo(y)` such that errors
	 * are reported using `bar(y)` instead. If an error back-transformation were
	 * automatically added to the parent node, then `0 < foo(y)` were mapped back (in error
	 * messages) to `0 < x`, and the custom mapping from `foo(y)` to `bar(y)` would be lost.
	 * Automatic error back-translations from old to new node are therefore only added to
	 * nodes that have been transformed themselves (or rather, if the `directlyRewritten`
	 * is true).
	 */
	/* Keep already attached transformations (if any) */
	newNodeTrafo := newMetaData.F3
	if directlyRewritten {
		/* Attach an error transformation (in the form of a node transformation) from new to
		 * old, but don't override any already attached transformations */
		newNodeTrafo = NewTrafos(
			newMetaData.F3.ETransformations(),
			newMetaData.F3.RTransformations(),
			newMetaData.F3.NTransformations().OrElse(func() rt.Option[ErrorNode] { return rt.Some(n) }))
	}
	return rt.As[Node](now.WithMeta(rt.T3(newMetaData.F1, newMetaData.F2, newNodeTrafo)))
}
