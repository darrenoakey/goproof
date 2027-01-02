// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/Algorithms.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

import "fmt"

// UnionFind translates Gobra's union assignments literally; it does not
// implement a transitive union operation, because upstream does not do so.
func UnionFind[T comparable](nodes []T, unionUse func(func(T, T))) (map[T]int, map[int]map[T]struct{}) {
	idx, order := indexAlgorithmNodes(nodes)
	id := map[int]int{}
	getID := func(k int) int {
		if res, ok := id[k]; ok {
			return res
		}
		res := len(id)
		id[k] = res
		return res
	}
	find := func(e T) int { return getID(algorithmNodeIndex(idx, e)) }
	unionUse(func(l, r T) {
		x := algorithmNodeIndex(idx, r)
		y := find(l)
		id[x] = y
	})
	nodeIDs := make(map[T]int, len(idx))
	for _, e := range order {
		nodeIDs[e] = getID(idx[e])
	}
	groups := map[int]map[T]struct{}{}
	for _, e := range order {
		addAlgorithmNodeToGroup(groups, find(e), e)
	}
	return nodeIDs, groups
}

type AlgorithmEdge[T comparable] struct{ Left, Right T }

type connectedStackEntry struct{ node, id int }

// Connected consumes edges as supplied, exactly as the original adjacency map.
// It does not silently insert reverse edges into that map.
func Connected[T comparable](nodes []T, edges []AlgorithmEdge[T]) (map[T]int, map[int]map[T]struct{}) {
	idx, order := indexAlgorithmNodes(nodes)
	n := len(idx)
	graph := map[int]map[int]struct{}{}
	for _, edge := range edges {
		l, r := algorithmNodeIndex(idx, edge.Left), algorithmNodeIndex(idx, edge.Right)
		addAlgorithmNodeToGroup(graph, l, r)
	}
	ids := connectedDFS(n, graph)
	nodeIDs := make(map[T]int, n)
	groups := map[int]map[T]struct{}{}
	for _, node := range order {
		id := ids[idx[node]]
		nodeIDs[node] = id
		addAlgorithmNodeToGroup(groups, id, node)
	}
	return nodeIDs, groups
}

func connectedDFS(n int, graph map[int]map[int]struct{}) []int {
	ids := make([]int, n)
	stack := make([]connectedStackEntry, n)
	for i := 0; i < n; i++ {
		ids[i] = -1
		stack[n-i-1] = connectedStackEntry{node: i, id: i}
	}
	// Translate the tail-recursive list walk. The end of stack is the list head.
	for len(stack) > 0 {
		entry := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if ids[entry.node] >= 0 {
			continue
		}
		for x := range graph[entry.node] {
			stack = append(stack, connectedStackEntry{node: x, id: entry.id})
		}
		ids[entry.node] = entry.id
	}
	return ids
}

func indexAlgorithmNodes[T comparable](nodes []T) (map[T]int, []T) {
	idx := make(map[T]int, len(nodes))
	order := make([]T, 0, len(nodes))
	for i, node := range nodes {
		if _, ok := idx[node]; !ok {
			order = append(order, node)
		}
		idx[node] = i
	}
	// Four-or-fewer Scala Map keys walk in insertion order. For larger maps,
	// CHAMP traversal would require the Scala hash/equality contract of T.
	// This port uses insertion order deterministically; UnionFind numeric IDs
	// for untouched nodes can therefore differ for five or more keys.
	return idx, order
}

func algorithmNodeIndex[T comparable](idx map[T]int, node T) int {
	i, ok := idx[node]
	if !ok {
		panic(fmt.Sprintf("key not found: %v", node))
	}
	return i
}

func addAlgorithmNodeToGroup[T comparable](groups map[int]map[T]struct{}, id int, node T) {
	group := groups[id]
	if group == nil {
		group = map[T]struct{}{}
		groups[id] = group
	}
	group[node] = struct{}{}
}
