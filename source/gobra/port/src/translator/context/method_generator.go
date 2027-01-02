// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/util/MethodGenerator.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - vpr is the flat Go package of the Viper port, gobra-direct/viper/silver; nodes are pointers.
//   - vpr.MethodCall(method, args, targets)(pos, info, errT) is the companion apply, vpr.MethodCallObj.Apply.
//   - genMap is an rt.MutMap, whose keys compare with Scala == (rt.Equal), as in the Scala Map[T, _].
//     Pointer key types without Equals or Product methods still compare by identity.
package context

import (
	"slices"

	"gobra-direct/translator/library"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// methodGeneratorState holds the mutable state of a MethodGenerator.
type methodGeneratorState[T any] struct {
	// generated holds methods in creation order; Finalize emits newest first (Scala list prepend).
	generated []*vpr.Method
	genMap    *rt.MutMap[T, *vpr.Method]
}

// MethodGenerator mirrors `trait MethodGenerator[T] extends Generator`.
type MethodGenerator[T any] struct {
	state     *methodGeneratorState[T]
	genMethod func(x T, ctx Context) *vpr.Method
}

var _ library.Generator = MethodGenerator[int]{}

// NewMethodGenerator constructs a MethodGenerator whose methods are produced by genMethod.
func NewMethodGenerator[T any](genMethod func(x T, ctx Context) *vpr.Method) MethodGenerator[T] {
	return MethodGenerator[T]{
		state:     &methodGeneratorState[T]{genMap: rt.NewMutMap[T, *vpr.Method]()},
		genMethod: genMethod,
	}
}

// Finalize emits every generated method to addMemberFn.
func (g MethodGenerator[T]) Finalize(addMemberFn func(vpr.Member)) {
	for i := len(g.state.generated) - 1; i >= 0; i-- {
		addMemberFn(g.state.generated[i])
	}
}

// GetMethod returns the method generated for x, generating it on first use.
func (g MethodGenerator[T]) GetMethod(x T, ctx Context) *vpr.Method {
	if m, ok := g.state.genMap.Lookup(x); ok {
		return m
	}
	newMethod := g.genMethod(x, ctx)
	g.state.genMap.Put(x, newMethod)
	g.state.generated = append(g.state.generated, newMethod)
	return newMethod
}

// Apply calls the generated method with args, assigning results to targets. The Scala signature
// `apply(args, targets, x)(pos, info, errT)(ctx)` is curried in Go; position, info and error
// trafo come first and the context last.
func (g MethodGenerator[T]) Apply(args []vpr.Exp, targets []*vpr.LocalVar, x T) func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) func(ctx Context) *vpr.MethodCall {
	// Scala captures immutable Vector/Seq values in the partially applied
	// function. The native Silver constructor retains its argument slices;
	// isolate both the capture and every resulting call from mutable aliases.
	args = slices.Clone(args)
	targets = slices.Clone(targets)
	return func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) func(ctx Context) *vpr.MethodCall {
		return func(ctx Context) *vpr.MethodCall {
			method := g.GetMethod(x, ctx)
			return vpr.MethodCallObj.Apply(method, slices.Clone(args), slices.Clone(targets), pos, info, errT)
		}
	}
}
