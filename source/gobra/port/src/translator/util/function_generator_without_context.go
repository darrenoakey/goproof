// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/util/FunctionGenerator.scala.
// Moved out of translator/context (integrator, 2026-12-29) to break the
// context <-> library/conditions import cycle; the Context-taking FunctionGenerator
// stays in translator/context.

package util

import (
	"slices"

	"gobra-direct/translator/library"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

type functionGeneratorWithoutContextState[T any] struct {
	generated []*vpr.Function
	genMap    rt.Map[T, *vpr.Function]
}

// FunctionGeneratorWithoutContext mirrors `trait FunctionGeneratorWithoutContext[T] extends Generator`.
type FunctionGeneratorWithoutContext[T any] struct {
	state       *functionGeneratorWithoutContextState[T]
	genFunction func(x T) *vpr.Function
}

var _ library.Generator = FunctionGeneratorWithoutContext[int]{}

// NewFunctionGeneratorWithoutContext constructs a FunctionGeneratorWithoutContext.
func NewFunctionGeneratorWithoutContext[T any](genFunction func(x T) *vpr.Function) FunctionGeneratorWithoutContext[T] {
	return FunctionGeneratorWithoutContext[T]{
		state:       &functionGeneratorWithoutContextState[T]{genMap: rt.EmptyMap[T, *vpr.Function]()},
		genFunction: genFunction,
	}
}

// Finalize emits every generated function to addMemberFn.
func (g FunctionGeneratorWithoutContext[T]) Finalize(addMemberFn func(vpr.Member)) {
	for i := len(g.state.generated) - 1; i >= 0; i-- {
		addMemberFn(g.state.generated[i])
	}
}

// GetFunction returns the function generated for x, generating it on first use.
func (g FunctionGeneratorWithoutContext[T]) GetFunction(x T) *vpr.Function {
	if f, ok := g.state.genMap.Lookup(x); ok {
		return f
	}
	newFunc := g.genFunction(x)
	g.state.genMap = g.state.genMap.Updated(x, newFunc)
	g.state.generated = append(g.state.generated, newFunc)
	return newFunc
}

// Apply applies the generated function to args; `apply(args, x)(pos, info, errT)` in Scala.
func (g FunctionGeneratorWithoutContext[T]) Apply(args []vpr.Exp, x T) func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
	capturedArgs := slices.Clone(args)
	return func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
		// NewFuncApp retains the input slice; preserve the captured Scala Vector for repeated calls.
		return vpr.FuncAppObj.Apply(g.GetFunction(x), slices.Clone(capturedArgs), pos, info, errT)
	}
}
