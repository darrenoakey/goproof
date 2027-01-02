// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/util/FunctionGenerator.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Contains the trait FunctionGenerator[T] (with context). FunctionGeneratorWithoutContext[T] of the
// same Scala file is in translator/util/function_generator_without_context.go.
//
// Binding notes:
//   - vpr is the flat Go package of the Viper port, gobra-direct/viper/silver; nodes are pointers.
//   - vpr.FuncApp(func, args)(pos, info, errT) is the companion apply, vpr.FuncAppObj.Apply.
//   - ordinary genMap retains its existing rt.Map projection; the selected
//     source constructor takes reviewed actual typed source key operations.
//     Exactly one immutable Map owner is created.
package context

import (
	"slices"

	"gobra-direct/viper/deps/scalachamp"
	"gobra-direct/translator/library"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// functionGeneratorState holds the mutable state of a FunctionGenerator.
type functionGeneratorState[T any] struct {
	// generated holds functions in creation order; Finalize emits newest first (Scala list prepend).
	generated []*vpr.Function
	genMap    functionGeneratorCache[T]
}

// FunctionGenerator mirrors `trait FunctionGenerator[T] extends Generator`.
type FunctionGenerator[T any] struct {
	state     *functionGeneratorState[T]
	genFunction func(x T, ctx Context) *vpr.Function
}

var _ library.Generator = FunctionGenerator[int]{}

// NewFunctionGenerator constructs a FunctionGenerator whose functions are produced by genFunction.
func NewFunctionGenerator[T any](genFunction func(x T, ctx Context) *vpr.Function) FunctionGenerator[T] {
	return FunctionGenerator[T]{
		state:       &functionGeneratorState[T]{genMap: &legacyFunctionGeneratorCache[T]{values:rt.EmptyMap[T,*vpr.Function]()}},
		genFunction: genFunction,
	}
}

// Source FunctionGenerator.scala15–24, actual immutable Map owner.
// Only a selected producer with reviewed source key operations constructs
// this mode. No fallback to the ordinary cache when an operation is unknown.
type functionGeneratorCache[T any] interface{
    get(T)(*vpr.Function,bool)
    put(T,*vpr.Function)
}
type legacyFunctionGeneratorCache[T any] struct{ values rt.Map[T,*vpr.Function] }
func(c *legacyFunctionGeneratorCache[T])get(k T)(*vpr.Function,bool){return c.values.Lookup(k)}
func(c *legacyFunctionGeneratorCache[T])put(k T,v *vpr.Function){c.values=c.values.Updated(k,v)}

type scopedSourceFunctionGeneratorCache[T any] struct{values scalachamp.Map[T,*vpr.Function]}
func(c *scopedSourceFunctionGeneratorCache[T])get(k T)(*vpr.Function,bool){
    value,found,known:=c.values.Get(k)
    if !known{panic("source FunctionGenerator Map lookup unavailable")}
    return value,found
}
func(c *scopedSourceFunctionGeneratorCache[T])put(k T,v *vpr.Function){
    next,known:=c.values.Updated(k,v)
    if !known{panic("source FunctionGenerator Map update unavailable")}
    c.values=next
}

// Actual selected constructor; no producer may supply a guessed key law.
func NewScopedSourceFunctionGenerator[T any](keys *scalachamp.Ops[T],genFunction func(T,Context)*vpr.Function)FunctionGenerator[T]{
    ops,known:=scalachamp.NewMapOps(keys,func(a,b *vpr.Function)(bool,bool){
        if a==nil||b==nil{return false,false};return a==b,true
    })
    if !known{panic("source FunctionGenerator Map operations unavailable")}
    values,known:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
    if !known{panic("source FunctionGenerator Map initialization unavailable")}
    return FunctionGenerator[T]{state:&functionGeneratorState[T]{genMap:&scopedSourceFunctionGeneratorCache[T]{values:values}},genFunction:genFunction}
}

// Finalize emits every generated function to addMemberFn.
func (g FunctionGenerator[T]) Finalize(addMemberFn func(vpr.Member)) {
	for i := len(g.state.generated) - 1; i >= 0; i-- {
		addMemberFn(g.state.generated[i])
	}
}

// GetFunction returns the function generated for x, generating it on first use.
func (g FunctionGenerator[T]) GetFunction(x T, ctx Context) *vpr.Function {
	if f, ok := g.state.genMap.get(x); ok {
		return f
	}
	newFunc := g.genFunction(x, ctx)
	g.state.genMap.put(x,newFunc)
	g.state.generated = append(g.state.generated, newFunc)
	return newFunc
}

// Apply applies the generated function to args. The Scala signature
// `apply(args, x)(pos, info, errT)(ctx)` is curried in Go; the position, info and error
// trafo are supplied first and the context last.
func (g FunctionGenerator[T]) Apply(args []vpr.Exp, x T) func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) func(ctx Context) *vpr.FuncApp {
	// Capture the immutable Scala Vector's contents before returning the closures.
	args = slices.Clone(args)
	return func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) func(ctx Context) *vpr.FuncApp {
		return func(ctx Context) *vpr.FuncApp {
			fn := g.GetFunction(x, ctx)
			// NewFuncApp retains its input slice; keep repeated uses independent.
			return vpr.FuncAppObj.Apply(fn, slices.Clone(args), pos, info, errT)
		}
	}
}
