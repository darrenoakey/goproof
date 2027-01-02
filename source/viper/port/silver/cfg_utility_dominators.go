// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/cfg/utility/Dominators.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// Provides the dominator relation of a control flow graph.
//
// @param cfg The control flow graph.
// @tparam S The type of the statements in the control flow graph.
// @tparam E The type of the expressions in the control flow graph.
type Dominators[S, E any] struct {
	cfg Cfg[S, E]
	// Returns a map holding the indices of all blocks with respect to the depth
	// first order.
	indices *rt.MutMap[Block[S, E], int]
	// Returns a map representing the immediate dominator relation for the given
	// control flow graph.
	//
	// Note: The implementation assumes that the control flow graph is connected.
	//
	// Note: This implementation follows the paper "A Fast Algorithm for Finding
	// Dominators in a Flowgraph" by T. Lengauer and R. Tarjan.
	dominators rt.Map[Block[S, E], Block[S, E]]
}

func NewDominators[S, E any](cfg Cfg[S, E]) *Dominators[S, E] {
	x := &Dominators[S, E]{cfg: cfg}
	x.indices = rt.NewMutMap[Block[S, E], int]()
	x.dominators = x.computeDominators()
	return x
}

func (x *Dominators[S, E]) Cfg() Cfg[S, E] { return x.cfg }

// Returns the immediate dominator of the given block.
//
// @param block The block.
// @return The immediate dominator of the given block.
func (x *Dominators[S, E]) Dominator(block Block[S, E]) Block[S, E] {
	return x.dominators.Apply(block)
}

// Returns whether the given first block dominates the given second block.
// @param first  The first block.
// @param second The second block.
// @return True if and only if the given first block dominates the given
//         second block.
func (x *Dominators[S, E]) Dominates(first Block[S, E], second Block[S, E]) bool {
	if rt.Equal(first, second) {
		return true
	} else if rt.Equal(second, x.cfg.Entry()) {
		return false
	}
	return x.Dominates(first, x.dominators.Apply(second))
}

// Returns whether the given edge is a backedge of a natural loop, i.e., is
// a retrieving edge where the target dominates the source.
//
// @param edge The edge.
// @return True if and only if the given edge is a backedge.
func (x *Dominators[S, E]) IsBackedge(edge Edge[S, E]) bool {
	return x.indices.Apply(edge.Target()) <= x.indices.Apply(edge.Source()) && x.Dominates(edge.Target(), edge.Source())
}

// computeDominators is the initialiser of the val dominators.
func (x *Dominators[S, E]) computeDominators() rt.Map[Block[S, E], Block[S, E]] {
	// initialize and set up data structures
	cfg := x.cfg
	n := len(cfg.Blocks())
	blocks := make([]Block[S, E], n)
	parents := make([]int, n)
	ancestors := rt.Range(0, n)
	label := rt.Range(0, n)
	buckets := rt.Fill(n, func() *rt.MutSet[int] { return rt.NewMutSet[int]() })
	sdom := make([]int, n)
	idom := make([]int, n)

	// Helper function for the depth first search.
	//
	// @param block The block being visited.
	// @param index The dfs number of the block being visited.
	// @return The number of the last block visited during the recursive call.
	var dfs func(block Block[S, E], index int) int
	dfs = func(block Block[S, E], index int) int {
		// process current block
		x.indices.Put(block, index)
		blocks[index] = block
		sdom[index] = index
		// recursively process unvisited successors
		return rt.FoldLeft(cfg.Successors(block), index, func(current int, successor Block[S, E]) int {
			if x.indices.Contains(successor) {
				return current
			}
			next := current + 1
			parents[next] = index
			return dfs(successor, next)
		})
	}

	// Helper function that links the two given nodes in the forest of
	// auxiliary trees.
	//
	// @param parent The parent node.
	// @param child  The child node.
	link := func(parent int, child int) { ancestors[child] = parent }

	// Evaluates the the node with the smallest semi-dominator on the path
	// from the node with the given index to the root of the corresponding
	// auxiliary tree.
	//
	// @param index The index of the node.
	// @return The node with the properties described above.
	var evaluate func(index int) int
	evaluate = func(index int) int {
		ancestor := ancestors[index]
		if ancestor != index {
			// evaluate label of ancestor
			ancestorLabel := evaluate(ancestor)
			// update label
			if sdom[ancestorLabel] < sdom[label[index]] {
				// Upstream writes `label(index) == ancestorLabel` here: a comparison whose
				// result is discarded, so the label stays unchanged.
				_ = label[index] == ancestorLabel
			}
			// compress path
			ancestors[index] = ancestors[ancestor]
		}
		return label[index]
	}

	// perform depth first search
	dfs(cfg.Entry(), 0)

	// compute semi-dominators and implicitly define immediate dominators
	for index := n - 1; index > 0; index-- {
		// compute semi-dominator
		sdom[index] = rt.FoldLeft(
			rt.Map1(cfg.Predecessors(blocks[index]), x.indices.Apply),
			sdom[index],
			func(min_ int, pred int) int {
				evaluated := evaluate(pred)
				candidate := sdom[evaluated]
				return min(min_, candidate)
			})
		// update buckets
		buckets[sdom[index]].Add(index)
		// update forest of auxiliary trees
		parent := parents[index]
		link(parent, index)
		// implicitly compute immediate dominators
		bucket := buckets[parent]
		for _, v := range bucket.ToSeq() {
			u := evaluate(v)
			if sdom[u] < sdom[v] {
				idom[v] = u
			} else {
				idom[v] = parent
			}
		}
		bucket.Clear()
	}

	// explicitly define the immediate dominator
	for index := 1; index < n; index++ {
		if idom[index] != sdom[index] {
			idom[index] = idom[idom[index]]
		}
	}

	// create map representing the immediate dominator relation
	return rt.MapOf(rt.Map1(rt.Range(0, n), func(index int) rt.Tuple2[Block[S, E], Block[S, E]] {
		return rt.T2(blocks[index], blocks[idom[index]])
	})...)
}

type DominatorsObjT struct{ _ byte }

var DominatorsObj = &DominatorsObjT{}

func (*DominatorsObjT) Apply[S, E any](cfg Cfg[S, E]) *Dominators[S, E] { return NewDominators(cfg) }
