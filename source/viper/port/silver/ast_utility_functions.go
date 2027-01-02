// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/Functions.scala

package silver

import (
	"gobra-direct/viper/deps/jgrapht"

	"gobra-direct/viper/rt"
)

// Utility methods for functions.
type FunctionsT struct{ _ byte }

var Functions = &FunctionsT{}

type Functions_Edge[T any] struct{ source, target T }

func NewFunctions_Edge[T any](source T, target T) *Functions_Edge[T] {
	return &Functions_Edge[T]{source, target}
}

func (x *Functions_Edge[T]) Source() T               { return x.source }
func (x *Functions_Edge[T]) Target() T               { return x.target }
func (*Functions_Edge[T]) ProductPrefix() string     { return "Edge" }
func (x *Functions_Edge[T]) ProductElements() []any  { return []any{x.source, x.target} }

func (*FunctionsT) AllSubexpressions(func_ *Function) []Exp {
	return rt.Concat(func_.Pres(), func_.Posts(), func_.Body().ToSeq())
}

func (o *FunctionsT) AllSubexpressionsIncludingUnfoldings(program *Program, func_ *Function) []Exp {
	unfoldingsIn := func(e Exp) []*Unfolding {
		return Node_DeepCollect(e, func(n Node) (*Unfolding, bool) { u, ok := n.(*Unfolding); return u, ok })
	}
	visitedPredicates := rt.EmptySet[string]()
	subexpressions := o.AllSubexpressions(func_)
	unfoldings := rt.NewBuffer(rt.FlatMap(subexpressions, unfoldingsIn)...)
	i := 0
	for i < unfoldings.Len() {
		current := unfoldings.At(i)
		name := rt.As[*PredicateAccess](current.Acc().Loc()).PredicateName()
		if !visitedPredicates.Contains(name) {
			visitedPredicates = visitedPredicates.Plus(name)
			pred := program.FindPredicate(name)
			if bodyExp, ok := pred.Body().Unpack(); ok {
				subexpressions = rt.Append(subexpressions, bodyExp)
				unfoldings.Append(unfoldingsIn(bodyExp)...)
			}
		}
		i++
	}
	return subexpressions
}

// Returns the call graph of a given program (also considering specifications as calls).
//
// TODO: Memoize invocations of `getFunctionCallgraph`. Note that it's unclear how to derive a useful key from `subs`
func (*FunctionsT) GetFunctionCallgraph(program *Program, subs func(*Function) []Exp) *jgrapht.DefaultDirectedGraph[string] {
	graph := jgrapht.NewDefaultDirectedGraph[string]()

	for _, f := range program.Functions() {
		graph.AddVertex(f.Name())
	}

	process := func(f *Function, e Exp) {
		Node_Visit(e, func(n Node) (struct{}, bool) {
			if fa, ok := n.(*FuncApp); ok {
				graph.AddEdge(f.Name(), fa.Funcname())
				return struct{}{}, true
			}
			return struct{}{}, false
		})
	}

	for _, f := range program.Functions() {
		for _, e := range subs(f) {
			process(f, e)
		}
	}

	return graph
}

// Computes the height of every function.  If the height h1 of a function f1 is
// smaller than the height h2 of function f2, then f1 appears earlier in the
// topological sort of the SCC of the callgraph.
//
// Phrased differently, if a function f1 (transitively) calls another function
// f2, then f2 will have a greater height than f1 (or the same, if f2 in turn
// calls f1). If the flag considerUnfoldings is set, calls to f2 in the body of
// a predicate that is unfolded by f1 are also taken into account.
func (o *FunctionsT) Heights(program *Program, considerUnfoldings bool) rt.Map[string, int] {
	result := rt.NewMutMap[string, int]()

	// Compute the call-graph over all functions in the given program.
	// An edge from f1 to f2 denotes that f1 calls f2, either in the function
	// body or in the specifications. If the flag considerUnfoldings is set,
	// an edge can also mean that f1 unfolds a predicate in whose body f2
	// is called.
	subs := o.AllSubexpressions
	if considerUnfoldings {
		subs = func(f *Function) []Exp { return o.AllSubexpressionsIncludingUnfoldings(program, f) }
	}
	callGraph := o.GetFunctionCallgraph(program, subs)

	// Get all strongly connected components (SCCs) of the call-graph, represented as
	// sets of functions.
	stronglyConnectedSets := jgrapht.NewGabowStrongConnectivityInspector(callGraph).StronglyConnectedSets()

	// Will represent the condensation of the call-graph, i.e., the call-graph,
	// but where each strongly connected component has been condensed into a
	// single node.
	// Here a vertex is the index of its SCC in stronglyConnectedSets, since vertices must be comparable.
	condensedCallGraph := jgrapht.NewDefaultDirectedGraph[int]()
	// Add each SCC as a vertex to the condensed call-graph
	for i := range stronglyConnectedSets {
		condensedCallGraph.AddVertex(i)
	}

	condensationOf := func(func_ string) int {
		i := rt.IndexWhere(stronglyConnectedSets, func(s []string) bool { return rt.Contains(s, func_) })
		if i < 0 {
			panic(rt.NewNoSuchElementException("None.get"))
		}
		return i
	}

	// Add edges from the call-graph (between individual functions) as edges
	// between their corresponding SCCs in the condensed call-graph, but only
	// if this does not result in a cycle.
	for _, e := range callGraph.EdgeSet() {
		sourceSet := condensationOf(callGraph.GetEdgeSource(e))
		targetSet := condensationOf(callGraph.GetEdgeTarget(e))

		if sourceSet != targetSet {
			condensedCallGraph.AddEdge(sourceSet, targetSet)
		}
	}

	// The behaviour of TopologicalOrderIterator is undefined if it is applied
	// to a cyclic graph, hence this check.
	rt.Assert(!jgrapht.NewCycleDetector(condensedCallGraph).DetectCycles(), func() string {
		return "Expected acyclic graph, but found at least one cycle"
	})

	// Traverse the condensed call-graph in topological order while increasing
	// the function height. Each function in a condensed vertex (an SCC) gets
	// the same height.
	height := 0
	for it := jgrapht.NewTopologicalOrderIterator(condensedCallGraph); it.HasNext(); {
		for _, func_ := range stronglyConnectedSets[it.Next()] {
			result.Put(func_, height)
		}
		height++
	}

	return result.ToMap()
}

// Helper method for finding the recursive function calls in f's body, and pairing them with the unfolding expressions they occur under.
// This can be useful for axiomatisation of functions, and possible for termination checking.
//
// Note that the LHS of unfolding expressions is not recursed into (we might want to revisit this decision).
//
// @param f The function whose body we want to analyse
// @return A sequence of pairs of function application with the sequence of unfoldings (outermost-first) under which they occur
func (*FunctionsT) RecursiveCallsAndSurroundingUnfoldings(f *Function) []rt.Tuple2[*FuncApp, []*Unfolding] {
	var result []rt.Tuple2[*FuncApp, []*Unfolding]

	var recordCallsAndUnfoldings func(e Node, ufs []*Unfolding)
	recordCallsAndUnfoldings = func(e Node, ufs []*Unfolding) {
		Node_ShallowCollect(e, func(n Node) (struct{}, bool) {
			switch x := n.(type) {
			case *Let:
				// Upstream's pattern shadows e, so it replaces the bound expression by the body in itself.
				recordCallsAndUnfoldings(x.Exp().Replace(x.Exp(), x.Body()), ufs)
			case *Unfolding:
				recordCallsAndUnfoldings(x.Body(), rt.Append(ufs, x)) // note: acc is not recursively-processed - we may want to revisit this decision
			case *FuncApp:
				if x.Funcname() == f.Name() {
					result = rt.Prepend(rt.T2(x, ufs), result)
				}
				for _, arg := range x.Args() {
					recordCallsAndUnfoldings(arg, ufs)
				}
			default:
				return struct{}{}, false
			}
			return struct{}{}, true
		})
	}

	f.Body().Foreach(func(b Exp) { recordCallsAndUnfoldings(b, nil) })
	return result
}

// Returns all cycles formed by functions that (transitively) recurse via their precondition.
//
// @param program The program that defines the functions to check for cycles.
// @return A map from functions to sets of functions. If a function `f` maps to a set of
//         functions `fs`, then `f` (transitively) recurses via its precondition, and the
//         formed cycles involves the set of functions `fs`.
func (o *FunctionsT) FindFunctionCyclesViaPreconditions(program *Program) rt.Map[string, rt.Set[string]] {
	return o.FindFunctionCyclesVia(program, (*Function).Pres, o.AllSubexpressions)
}

// Returns all cycles formed by functions that (transitively through certain subexpressions)
// recurse via certain expressions.
//
// @param program The program that defines the functions to check for cycles.
// @param via The expression the cycle has to go through.
// @param subs The expressions the cycle can go through transitively
// @return A map from functions to sets of functions. If a function `f` maps to a set of
//         functions `fs`, then `f` (transitively) recurses via, and the
//         formed cycles involves the set of functions `fs`.
func (o *FunctionsT) FindFunctionCyclesVia(program *Program, via func(*Function) []Exp, subs func(*Function) []Exp) rt.Map[string, rt.Set[string]] {
	viaSubs := func(entryFunc *Function) func(*Function) []Exp {
		return func(otherFunc *Function) []Exp {
			if rt.Equal(otherFunc, entryFunc) {
				return via(otherFunc)
			}
			return subs(otherFunc)
		}
	}

	return rt.MapOf(rt.FlatMap(program.Functions(), func(func_ *Function) []rt.Tuple2[string, rt.Set[string]] {
		graph := o.GetFunctionCallgraph(program, viaSubs(func_))
		return o.findCycles(graph, func_).ToSeq()
	})...)
}

// Returns all cycles formed by functions that (transitively through certain subexpressions)
// recurse via certain expressions. This is an optimized version of `findFunctionCyclesVia` in case
// `via` and `subs` are equivalent.
//
// @param program The program that defines the functions to check for cycles.
// @param via     The expression the cycle has to go through.
// @return A map from functions to sets of functions. If a function `f` maps to a set of
//         functions `fs`, then `f` (transitively) recurses via, and the
//         formed cycles involves the set of functions `fs`.
func (o *FunctionsT) FindFunctionCyclesViaOptimized(program *Program, via func(*Function) []Exp) rt.Map[string, rt.Set[string]] {
	graph := o.GetFunctionCallgraph(program, via)
	return rt.MapOf(rt.FlatMap(program.Functions(), func(func_ *Function) []rt.Tuple2[string, rt.Set[string]] {
		return o.findCycles(graph, func_).ToSeq()
	})...)
}

func (*FunctionsT) findCycles(graph *jgrapht.DefaultDirectedGraph[string], func_ *Function) rt.Option[rt.Tuple2[string, rt.Set[string]]] {
	cycleDetector := jgrapht.NewCycleDetector(graph)
	cycle := cycleDetector.FindCyclesContainingVertex(func_.Name())
	if len(cycle) == 0 {
		return rt.None[rt.Tuple2[string, rt.Set[string]]]()
	}
	return rt.Some(rt.T2(func_.Name(), rt.SetOf(cycle...)))
}
