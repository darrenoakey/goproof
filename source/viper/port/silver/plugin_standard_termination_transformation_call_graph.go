// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/transformation/CallGraph.scala

package silver

import (
	"gobra-direct/viper/deps/jgrapht"
	"gobra-direct/viper/rt"
)

type CallGraphT struct{ _ byte }

var CallGraph = &CallGraphT{}

// MutuallyRecursiveVertices returns the sets of recursively dependent vertices.
func (*CallGraphT) MutuallyRecursiveVertices[V comparable](graph *jgrapht.DefaultDirectedGraph[V]) []rt.Set[V] {
	stronglyConnected := jgrapht.NewKosarajuStrongConnectivityInspector(graph)
	return rt.Map1(stronglyConnected.StronglyConnectedSets(), func(vertices []V) rt.Set[V] {
		return rt.SetOf(vertices...)
	})
}

// ClearlyNonRecursiveVertices returns vertices that are clearly not recursive
// and do not depend on recursive vertices. As in Scala, this removes the
// incoming edges of each leaf from graph.
func (*CallGraphT) ClearlyNonRecursiveVertices[V comparable](graph *jgrapht.DefaultDirectedGraph[V]) rt.Set[V] {
	// get all vertices which do not have any out-edge.
	leaves := rt.Filter(graph.VertexSet(), func(v V) bool { return graph.OutDegreeOf(v) == 0 })
	accumulator := rt.EmptySet[V]()
	for len(leaves) != 0 {
		head := leaves[0]
		// border vertices without head vertex and new border vertices added to it
		leaves = leaves[1:]
		for _, edge := range graph.IncomingEdgesOf(head) {
			from := graph.GetEdgeSource(edge)
			graph.RemoveEdge(edge)
			if graph.OutDegreeOf(from) == 0 {
				// from vertex can be added to border vertices
				leaves = append(leaves, from)
			}
		}
		accumulator = accumulator.Plus(head)
	}
	return accumulator
}
