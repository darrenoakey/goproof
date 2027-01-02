// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/util/PrimitiveGenerator.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
package util

import (
	"slices"

	"gobra-direct/translator/library"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// PrimitiveGenerator mirrors `object PrimitiveGenerator { trait PrimitiveGenerator[-A, +R] extends (A => R) with Generator }`.
// Its contravariant input and covariant output are not expressible in Go; the Go type is invariant.
type PrimitiveGenerator[A comparable, R any] struct {
	state *primitiveGeneratorState
	gen   func(v A) (R, []vpr.Member)
}

// primitiveGeneratorState holds the set of generated members.
type primitiveGeneratorState struct {
	generated rt.Set[vpr.Member]
}

var _ library.Generator = PrimitiveGenerator[int, int]{}

// Gen returns the result of the generator for v together with the members it produced,
// mirroring the abstract `def gen(v: A): (R, Vector[vpr.Member])`.
func (g PrimitiveGenerator[A, R]) Gen(v A) (R, []vpr.Member) {
	return g.gen(v)
}

// Apply computes the result for v and records the members it produced (Scala `apply(v)`).
func (g PrimitiveGenerator[A, R]) Apply(v A) R {
	r, ss := g.gen(v)
	g.state.generated = g.state.generated.PlusAll(ss)
	return r
}

// Finalize emits every recorded member to addMemberFn.
func (g PrimitiveGenerator[A, R]) Finalize(addMemberFn func(vpr.Member)) {
	g.state.generated.Foreach(addMemberFn)
}

// NewSimpleGenerator mirrors `PrimitiveGenerator.simpleGenerator[A <: AnyRef, R](f)`. The Scala
// `cachedComputation` memoises f per input; this is provided by gobrautil.CachedComputation.
func NewSimpleGenerator[A comparable, R any](f func(v A) (R, []vpr.Member)) PrimitiveGenerator[A, R] {
	cached := gobrautil.CachedComputation(func(v A) rt.Tuple2[R, []vpr.Member] {
		r, members := f(v)
		// Scala caches an immutable Vector, not the producer's mutable slice.
		return rt.T2(r, slices.Clone(members))
	})
	return PrimitiveGenerator[A, R]{
		state: &primitiveGeneratorState{},
		gen: func(v A) (R, []vpr.Member) {
			result := cached(v)
			// A Gen caller cannot mutate the cached Scala Vector through its result.
			return result.F1, slices.Clone(result.F2)
		},
	}
}
