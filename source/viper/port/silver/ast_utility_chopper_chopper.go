// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/chopper/Chopper.scala

package silver

import (
	"cmp"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"slices"
	"strings"
	"time"

	"gobra-direct/viper/rt"
)

// Chopper uses the standard Viper AST dependency rules.
type ChopperT struct{ chopperLikeBase }
var Chopper = &ChopperT{}

// ChopperLike reduces a program by selecting proof obligations, taking their
// dependencies, and then greedily merging the minimal subprograms. Chopping is
// ordinarily applied after plugin rewriting, and quantifiers need triggers.
type ChopperLike interface {
	Chop(*Program, rt.Option[func(Member) bool], rt.Option[int], Penalty[Vertex]) []*Program
	Chop2(*Program, rt.Set[string]) rt.Option[*Program]
	ChopWithMetrics(*Program, rt.Option[func(Member) bool], rt.Option[int], Penalty[Vertex]) ([]*Program, *Metrics)
}

type chopperLikeBase struct { pluginAware bool }

// chops `choppee` into multiple Viper programs.
//
// Chopping proceeds in three phases:
//
// 1) The set of 'important members' is identified.
// If `selection` is none, then the important members are all members of `choppee` that
// induce a proof obligation, i.e. methods, functions, and predicates.
// Otherwise, if `selection` is not none, then the important members are all members of `choppee` that
// satisfy `selection.get`.
//
// 2) For each important member M, a separate Viper program is generated that contains
// exactly the important member M together with all dependencies of the important member M that are
// required to verify the important member M. The generated program is the smallest
// subset of `choppee` required to verify an important member.
// Direct dependencies are computed by [[Edges.dependencies]] and a reachability algorithm
// is used to compute the transitive closure of the dependencies.
// The dependency analysis distinguishes between method spec and method body,
// predicate signatures and predicate bodies, individual domain functions, and individual domain axioms.
//
// 3) Generated programs for different important members are merged.
// Merging is done greedily: `penalty` defines the penalty of merging two programs.
// Consecutively, two programs with the lowest merging penalty are merged until
// (1) there are no two programs with a merging penalty <= 0 and,
// (2) if `bound` is not none, the number of remaining programs is less than or equal `bound`.
//
//
// Note that each method body is contained in at most one of the returned Viper programs.
// However, functions, predicates, fields, etc may be contained in more than one of the returned Viper programs.
// As a consequence, error messages may have to be deduplicated when combining the error messages
// for all returned Viper programs. Members that are not dependencies of important nodes are not contained
// in any of the returned programs.
//
// The chopper does not support AST nodes introduced by Viper plugins. However, the chopper can be
// invoked after the AST nodes are translated through SilverPlugin.beforeVerify. Furthermore, in the
// input Viper program, all quantified expressions must have triggers.
// A version of the chopper that is compatible with the termination plugin is defined below.
//
// @param choppee   Targeted program.
// @param selection Specifies which members of the program should be verified.
//                  If none, then all members that induce a proof obligation are verified.
// @param bound     Specifies upper bound on the number of returned programs.
//                  If none, then maximum number of programs is returned.
// @param penalty   Specifies penalty of merging programs. Two default implementations are provided.
//                  [[Penalty.DefaultWithoutForcedMerge]] defines that the penalty of a merge is always > 0.
// @return Chopped programs.
func (c *chopperLikeBase) Chop(choppee *Program, selection rt.Option[func(Member) bool], bound rt.Option[int], penalty Penalty[Vertex]) []*Program {
	programs, _ := c.ChopWithMetrics(choppee, selection, bound, penalty)
	return programs
}

// chops `choppee` into a single Viper program containing only the selected members. See [[chop]] for more details.
//
// @param choppee   Targeted program.
// @param selection Specifies the names of all members that should be verified.
// @return Chopped program, if anything was selected.
func (c *chopperLikeBase) Chop2(choppee *Program, selection rt.Set[string]) rt.Option[*Program] {
	programs, _ := c.ChopWithMetrics(choppee, rt.Some(func(m Member) bool { return selection.Contains(m.Name()) }), rt.Some(1), Default)
	if len(programs) == 0 { return rt.None[*Program]() }
	return rt.Some(programs[0])
}

// chops `choppee` into multiple Viper programs and returns metrics. See [[chop]] for more details.
//
// @param choppee   Targeted program.
// @param selection Specifies which members of the program should be verified.
//                  If none, then all members that induce a proof obligation are verified.
// @param bound     Specifies upper bound on the number of returned programs.
//                  If none, then maximum number of programs is returned.
// @param penalty   Specifies penalty of merging programs. Two default implementations are provided.
//                  [[Penalty.DefaultWithoutForcedMerge]] defines that the penalty of a merge is always > 0.
// @return Chopped programs and metrics.
func (c *chopperLikeBase) ChopWithMetrics(choppee *Program, selection rt.Option[func(Member) bool], bound rt.Option[int], penalty Penalty[Vertex]) ([]*Program, *Metrics) {
	graph := c.ToGraph(choppee, selection)
	parts, metrics := Cut_BoundedCut(graph, bound, penalty)
	var programs []*Program
	for _, part := range parts {
		if program, ok := graph.Unapply(part).Unpack(); ok {
			programs = append(programs, program)
		}
	}
	return programs, metrics
}

func (c *chopperLikeBase) ToGraph(program *Program, selection rt.Option[func(Member) bool]) *ViperGraph {
	return ViperGraphs_ToGraph(program, selection, c.pluginAware)
}

// Metrics records the original number of parts and the three measured phases.
// The durations are exact rational seconds, rounded to two decimal places.
type Metrics struct {
	maxNumberOfParts int
	timeSCC rt.Option[*big.Rat]
	timeCutting *big.Rat
	timeMerging *big.Rat
}

func NewMetrics(maxNumberOfParts int, timeSCC rt.Option[*big.Rat], timeCutting, timeMerging *big.Rat) *Metrics {
	return &Metrics{maxNumberOfParts: maxNumberOfParts, timeSCC: timeSCC, timeCutting: timeCutting, timeMerging: timeMerging}
}
func (m *Metrics) MaxNumberOfParts() int { return m.maxNumberOfParts }
func (m *Metrics) TimeSCC() rt.Option[*big.Rat] { return m.timeSCC }
func (m *Metrics) TimeCutting() *big.Rat { return m.timeCutting }
func (m *Metrics) TimeMerging() *big.Rat { return m.timeMerging }
func (*Metrics) ProductPrefix() string { return "Metrics" }
func (m *Metrics) ProductElements() []any { return []any{m.maxNumberOfParts, m.timeSCC, m.timeCutting, m.timeMerging} }

// Equals is the case class equality: BigDecimal compares by value, whereas rt.Equal compares *big.Rat by reference.
func (m *Metrics) Equals(other any) bool {
	o, ok := other.(*Metrics)
	if !ok || m.maxNumberOfParts != o.maxNumberOfParts || m.timeSCC.IsDefined() != o.timeSCC.IsDefined() {
		return false
	}
	if m.timeSCC.IsDefined() && m.timeSCC.Get().Cmp(o.timeSCC.Get()) != 0 {
		return false
	}
	return m.timeCutting.Cmp(o.timeCutting) == 0 && m.timeMerging.Cmp(o.timeMerging) == 0
}

func (m *Metrics) HashCode() int32 {
	return rt.Hash([]any{m.ProductPrefix(), m.maxNumberOfParts, m.timeSCC.Map((*big.Rat).RatString), m.timeCutting.RatString(), m.timeMerging.RatString()})
}

// String prints the times as BigDecimals with scale 2.
func (m *Metrics) String() string {
	seconds := func(t *big.Rat) string { return t.FloatString(2) }
	return fmt.Sprintf("Metrics(%d,%s,%s,%s)", m.maxNumberOfParts, rt.Str(m.timeSCC.Map(seconds)), seconds(m.timeCutting), seconds(m.timeMerging))
}

type Cut interface {
	Is_Cut()
}

// Cut_BoundedCut returns a set of chopped programs where the number of programs is bounded by `bound`.
//
// @param graph   Graph representation of the Viper program.
// @param bound   Specifies upper bound on the number of returned programs.
//
//	If none, then maximum number of programs is returned.
//
// @param penalty Specifies penalty of merging programs.
// @tparam T Node Type. (Never used upstream and not inferable in Go, hence dropped here.)
// @return Set of programs.
func Cut_BoundedCut(graph *ViperGraph, bound rt.Option[int], penalty Penalty[Vertex]) ([]rt.Set[int], *Metrics) {
	rt.Require(bound.Forall(func(b int) bool { return b > 0 }), func() string {
		return fmt.Sprintf("Got %s as the size of the cut, but expected positive number", rt.Str(bound))
	})

	// During intermediate steps, programs are represented as sorted lists of ints.
	// This representation makes merging programs linear time, which is done by [[penaltyAndMerge]].
	// Furthermore, by pairing a node with its contribution to the merge penalty,
	// the merge penalty can, together with the merging, be computed in linear time, too.

	timeSCC := rt.None[*big.Rat]()
	timeCutting := new(big.Rat)
	timeMerging := new(big.Rat)
	maxNumberOfParts := 0
	var forallSmallNode func(f func(int) bool) bool // for the safety check

	var result []rt.Set[int]
	if len(graph.importantNodes) <= 2 {
		t1 := time.Now()
		smallestPrograms := Cut_SmallestCutWithCycles(
			graph.numberOfNodes, graph.importantNodes, graph.edges, func(x int) int { return x },
		)
		t2 := time.Now()
		mergedPrograms := Cut_MergePrograms(smallestPrograms, bound, Penalty_ContravariantLift(penalty, graph.toVertex), cmp.Compare[int])
		res := rt.Map1(mergedPrograms, func(p []int) rt.Set[int] { return rt.SetOf(p...) })
		t3 := time.Now()
		timeCutting = cutSeconds(t2.Sub(t1))
		timeMerging = cutSeconds(t3.Sub(t2))
		maxNumberOfParts = len(smallestPrograms)
		forallSmallNode = func(f func(int) bool) bool {
			return rt.Forall(smallestPrograms, func(p []int) bool { return rt.Forall(p, f) })
		}
		result = res
	} else {
		t0 := time.Now()
		_, idToSCC, sccEdges := SCC_FastCompute(graph.numberOfNodes, graph.edges)
		sccNodes := rt.Map1(graph.importantNodes, idToSCC) // may contain duplicates, but smallestCut can deal with that
		t1 := time.Now()
		// SCC.fastCompute guarantees that sccEdges has no cycles
		smallestPrograms := Cut_SmallestCutWithoutCycles(graph.numberOfNodes, sccNodes, sccEdges, func(x *Component[int]) int { return x.Proxy() })
		t2 := time.Now()
		mergedPrograms := Cut_MergePrograms(
			smallestPrograms, bound,
			Penalty_ContravariantSumLift(penalty, func(c *Component[int]) []Vertex { return rt.Map1(c.Nodes(), graph.toVertex) }),
			SCCObj.OrderingIntComponent(),
		)
		res := rt.Map1(mergedPrograms, func(p []*Component[int]) rt.Set[int] {
			return rt.SetOf(p...).FlatMap(func(c *Component[int]) []int { return c.Nodes() })
		})
		t3 := time.Now()
		timeSCC = rt.Some(cutSeconds(t1.Sub(t0)))
		timeCutting = cutSeconds(t2.Sub(t1))
		timeMerging = cutSeconds(t3.Sub(t2))
		maxNumberOfParts = len(smallestPrograms)
		forallSmallNode = func(f func(int) bool) bool {
			return rt.Forall(smallestPrograms, func(p []*Component[int]) bool {
				return rt.Forall(p, func(c *Component[int]) bool { return rt.Forall(c.Nodes(), f) })
			})
		}
		result = res
	}

	metrics := NewMetrics(maxNumberOfParts, timeSCC, timeCutting, timeMerging)

	// Safety check validating the result partially.
	{
		containedInResult := make([]bool, graph.numberOfNodes)
		for _, program := range result {
			for _, node := range program.ToSeq() {
				containedInResult[node] = true
			}
		}
		// check all nodes of the smallest programs are present (no node should be lost)
		smallestProgramContainedInResult := forallSmallNode(func(node int) bool { return containedInResult[node] })
		rt.Assert(smallestProgramContainedInResult, func() string { return "Chopper Error: Lost nodes during merging step." })

		containedInSmallest := make([]bool, graph.numberOfNodes)
		forallSmallNode(func(node int) bool { containedInSmallest[node] = true; return true })
		// checks all selected notes are present in the result
		selectedNodesContainedInSmallest := rt.Forall(graph.importantNodes, func(node int) bool { return containedInSmallest[node] })
		rt.Assert(selectedNodesContainedInSmallest, func() string { return "Chopper Error: Not all selected nodes present in solution." })
	}

	return result, metrics
}

// cutSeconds is BigDecimal(nanos / 1e9d).setScale(2, BigDecimal.RoundingMode.HALF_UP).
func cutSeconds(d time.Duration) *big.Rat {
	r, ok := new(big.Rat).SetString(rt.FormatF(float64(d.Nanoseconds())/1e9, 2))
	if !ok {
		panic(rt.NewRuntimeException("invalid duration: " + d.String()))
	}
	return r
}

// cutState stores the state of a node in Cut_SmallestCutWithoutCycles.
type cutState interface{ isCutState() }

type cutNotVisited struct{}
type cutNotFinalized struct{}
type cutFinalized struct{ startId int }

func (cutNotVisited) isCutState()   {}
func (cutNotFinalized) isCutState() {}
func (cutFinalized) isCutState()    {}

// Cut_SmallestCutWithoutCycles returns the set of smallest possible programs.
//
// @param N     Number of nodes.
// @param nodes Nodes that must be included. The vector may be unsorted and may contain duplicates.
// @param edges Edges of the dependency graph. The graph must have no cycles.
//
//	The graph contains an edge (i,j) iff `edges(i).contains(j)`.
//
// @param id    Mapping from nodes to node ids. The result is used as the index for `edges`.
// @tparam T Node type.
// @return Set of smallest possible programs. A program is represented as a *sorted* list of nodes.
func Cut_SmallestCutWithoutCycles[T any](N int, nodes []T, edges [][]T, id func(T) int) [][]T {
	// Computes which of the nodes in `nodes` are dominating, i.e. not reached by other nodes in `nodes`,
	// and then returns for each dominating node, the set of reachable nodes in a separate sorted list.

	// Stores state of a node
	state := make([]cutState, N)
	for i := range state {
		state[i] = cutNotVisited{}
	}

	// Stores whether a node is not a root.
	notRoot := make([]bool, N)

	// Stores all dependencies of a node (including itself).
	// Serves as memoization table.
	reachableNodes := make([][]T, N)

	// Traverses the graph in depth-first search traversal order.
	// Since it computes the additional information described above,
	// it is not replaced with a call to an existing depth-first search implementation from a library.
	dfs := func(start T) {
		stack := []T{start}
		startId := id(start)

		for len(stack) > 0 {
			node := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			nodeId := id(node)

			switch s := state[nodeId].(type) {
			case cutNotVisited:
				state[nodeId] = cutNotFinalized{}
				// visit this node again after visiting the children
				stack = append(stack, node)
				stack = append(stack, edges[nodeId]...)
			case cutNotFinalized:
				state[nodeId] = cutFinalized{startId}
				// children were visited, so now the result can be computed
				reachableNodes[nodeId] = rt.FoldLeft(edges[nodeId], []T{node}, func(result []T, neighbor T) []T {
					return cutSortedUnion(result, reachableNodes[id(neighbor)], id)
				})
			case cutFinalized:
				if s.startId == startId {
					// node was visited in another call to dfs with the same argument (`nodes` may contain duplicates).
				} else {
					// node was visited in another call to dfs with a different argument.
					notRoot[nodeId] = true
				}
			default:
				panic(rt.NewMatchError(s))
			}
		}
	}

	for _, node := range nodes {
		dfs(node)
	}
	var out [][]T
	for _, node := range nodes {
		nodeId := id(node)
		if !notRoot[nodeId] {
			out = append(out, reachableNodes[nodeId])
		}
	}
	return out
}

// cutSortedUnion is `++` on two immutable.SortedSets that are ordered by `id`.
// Sorted sets are represented as sorted slices without duplicates. Returns a fresh slice.
func cutSortedUnion[T any](l, r []T, id func(T) int) []T {
	out := make([]T, 0, len(l)+len(r))
	i, j := 0, 0
	for i < len(l) && j < len(r) {
		comp := cmp.Compare(id(l[i]), id(r[j]))
		if comp == 0 {
			out = append(out, l[i])
			i++
			j++
		} else if comp < 0 {
			out = append(out, l[i])
			i++
		} else {
			out = append(out, r[j])
			j++
		}
	}
	out = append(out, l[i:]...)
	return append(out, r[j:]...)
}

// Cut_SmallestCutWithCycles returns the set of smallest possible programs.
//
// @param N     Number of nodes.
// @param nodes Nodes that must be included. The vector may be unsorted and may contain duplicates.
// @param edges Edges of the dependency graph. The graph may have cycles.
//
//	The graph contains an edge (i,j) iff `edges(i).contains(j)`.
//
// @param id    Mapping from nodes to node ids. The result is used as the index for `edges`.
// @tparam T Node type.
// @return Set of smallest possible programs. A program is represented as a *sorted* list of nodes.
func Cut_SmallestCutWithCycles[T any](N int, nodes []T, edges [][]T, id func(T) int) [][]T {
	// Computes which of the nodes in `nodes` are dominating, i.e. not reached by other nodes in `nodes`,
	// and then returns for each dominating node, the set of reachable nodes in a separate sorted list.

	// Stores whether a node was visited by any call to dfs.
	globalVisited := make([]bool, N)

	// Stores whether a node is not a root.
	notRoot := make([]bool, N)

	// Stores all dependencies of a node (including itself).
	reachableNodes := make([][]T, N)

	// Traverses the graph in depth-first search traversal order.
	// Since it computes the additional information described above,
	// it is not replaced with a call to an existing depth-first search implementation from a library.
	dfs := func(start T) {
		stack := []T{start}
		// mutable.SortedSet ordered by `id`: every id is added at most once (localVisited), sorted below.
		var result []T

		// Stores whether a node was visited by this call to dfs.
		localVisited := make([]bool, N)

		for len(stack) > 0 {
			node := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			nodeId := id(node)

			if !localVisited[nodeId] {
				localVisited[nodeId] = true

				if globalVisited[nodeId] {
					notRoot[nodeId] = true
				}
				globalVisited[nodeId] = true

				result = append(result, node)
				stack = append(stack, edges[nodeId]...)
			}
		}
		reachableNodes[id(start)] = rt.SortBy(result, id)
	}

	for _, node := range nodes {
		dfs(node)
	}
	var out [][]T
	for _, node := range nodes {
		nodeId := id(node)
		if !notRoot[nodeId] {
			out = append(out, reachableNodes[nodeId])
		}
	}
	return out
}

// Cut_MergePrograms merges set of programs into smaller set of programs bounded by `bound`.
//
// @param programs Vector of programs. A program is represented as a *sorted* list of nodes.
// @param bound    Specifies upper bound on the number of returned programs.
//
//	If none, then maximum number of programs is returned.
//
// @param penalty  Specifies penalty of merging programs.
// @tparam T Node type.
// @return
func Cut_MergePrograms[T any](programs [][]T, bound rt.Option[int], penalty Penalty[T], order func(a, b T) int) [][]T {
	// A program is represented as a *sorted* list of nodes.
	// `sets` contains the current set of programs, where we use the keys to index the programs.
	// The code computes all combinations of merges together with their penalty and stores them in a priority queue.
	// The priority queue uses the inverted penalties as the ranking.
	//
	// Until the desired number of programs is reached, an element from the queue is popped and then:
	// 1) the code checks whether the merge is still valid (i.e. none of the operands has already been merged).
	// 2) the merge is computed.
	// 3) both operands of the merge are marked as invalid.
	// 4) all combinations of the merge result and all other programs are computed and added to the queue.

	type program = []rt.Tuple2[T, int]
	type merge = rt.Tuple3[int, rt.Tuple2[int, int], program]

	start := rt.Map1(programs, func(p []T) program {
		return rt.Map1(p, func(c T) rt.Tuple2[T, int] { return rt.T2(c, penalty.Penalty(c)) })
	})
	entries := make([]rt.Tuple2[int, program], len(start))
	for idx, p := range start {
		entries[idx] = rt.T2(idx, p)
	}
	sets := rt.NewMutMap(entries...) // current set of programs. Keys are used as indices.
	tableLength := cutHashTableLength(len(entries))
	counter := len(entries) // not used as key in map

	isAlive := func(x rt.Tuple2[int, int]) bool { return sets.Contains(x.F1) && sets.Contains(x.F2) } // checks if merge is valid based on indices
	exceedsBound := func() bool { return bound.Exists(func(b int) bool { return sets.Len() > b }) }

	// initial computation of all combinations
	var initial []merge // penalty, both indices, and merge result (in this order)
	for _, a := range entries {
		for _, b := range entries {
			if a.F1 < b.F1 {
				mergePenalty, rep := Cut_PenaltyAndMerge(a.F2, b.F2, penalty, order)
				initial = append(initial, rt.T3(mergePenalty, rt.T2(a.F1, b.F1), rep))
			}
		}
	}

	queue := newCutPriorityQueue(initial, func(x merge) int { return -x.F1 })

	for queue.nonEmpty() && (queue.head().F1 <= 0 || exceedsBound()) {
		x := queue.dequeue()
		for !isAlive(x.F2) && queue.nonEmpty() {
			x = queue.dequeue()
		} // dequeue until valid merge

		// if head had penalty 0 before, this might be outdated now.
		// Therefore, loop condition is checked again.
		if isAlive(x.F2) && (x.F1 <= 0 || exceedsBound()) {
			lIdx, rIdx, newRep := x.F2.F1, x.F2.F2, x.F3
			sets.Remove(lIdx)
			sets.Remove(rIdx)
			newIdx := counter
			counter += 1

			// compute new combinations of merge result with current sets of programs.
			for _, e := range cutHashMapEntries(sets, tableLength) {
				idx, rep := e.F1, e.F2
				mergePenalty, newNewRep := Cut_PenaltyAndMerge(rep, newRep, penalty, order)
				queue.enqueue(rt.T3(mergePenalty, rt.T2(idx, newIdx), newNewRep))
			}

			sets.Put(newIdx, newRep)
		}
	}

	return rt.Map1(cutHashMapEntries(sets, tableLength), func(e rt.Tuple2[int, program]) []T {
		return rt.Map1(e.F2, func(c rt.Tuple2[T, int]) T { return c.F1 })
	})
}

// cutHashTableLength is the table length of the scala.collection.mutable.HashMap built by
// mutable.Map(entries: _*) for n entries (load factor 0.75). Cut_MergePrograms never holds more than n
// entries afterwards, so that the table is never resized.
func cutHashTableLength(n int) int {
	capacity := 16
	if n > 0 {
		capacity = int(float64(n+1) / 0.75)
	}
	return min(int(1)<<bits.Len(uint(max(capacity-1, 4))), int(1)<<30)
}

// cutHashMapEntries lists the entries of `m` in the iteration order of scala.collection.mutable.HashMap:
// by bucket, and by hash within a bucket. rt.MutMap iterates in insertion order instead, but here the order
// is observable: it decides between merges with the same penalty and orders the returned programs.
func cutHashMapEntries[V any](m *rt.MutMap[int, V], tableLength int) []rt.Tuple2[int, V] {
	hash := func(k int) int {
		h := uint32(int32(k))
		return int(int32(h ^ h>>16))
	}
	return slices.SortedStableFunc(slices.Values(m.Entries()), func(a, b rt.Tuple2[int, V]) int {
		ha, hb := hash(a.F1), hash(b.F1)
		return cmp.Or(cmp.Compare(ha&(tableLength-1), hb&(tableLength-1)), cmp.Compare(ha, hb))
	})
}

// cutPriorityQueue is scala.collection.mutable.PriorityQueue with Ordering.by(rank): the same binary heap, so
// that elements with the same rank are dequeued in the same order.
type cutPriorityQueue[A any] struct {
	as   []A // as[0] is not used
	rank func(A) int
}

func newCutPriorityQueue[A any](elems []A, rank func(A) int) *cutPriorityQueue[A] {
	q := &cutPriorityQueue[A]{as: append(make([]A, 1, len(elems)+1), elems...), rank: rank}
	n := q.length()
	for i := n / 2; i >= 1; i-- {
		q.fixDown(i, n)
	}
	return q
}

func (q *cutPriorityQueue[A]) length() int      { return len(q.as) - 1 }
func (q *cutPriorityQueue[A]) nonEmpty() bool   { return q.length() > 0 }
func (q *cutPriorityQueue[A]) head() A          { return q.as[1] }
func (q *cutPriorityQueue[A]) lt(i, j int) bool { return q.rank(q.as[i]) < q.rank(q.as[j]) }
func (q *cutPriorityQueue[A]) swap(i, j int)    { q.as[i], q.as[j] = q.as[j], q.as[i] }

func (q *cutPriorityQueue[A]) enqueue(elem A) {
	q.as = append(q.as, elem)
	for k := q.length(); k > 1 && q.lt(k/2, k); k = k / 2 {
		q.swap(k, k/2)
	}
}

func (q *cutPriorityQueue[A]) dequeue() A {
	result := q.as[1]
	last := q.length()
	q.as[1] = q.as[last]
	var zero A
	q.as[last] = zero // erase reference from array
	q.as = q.as[:last]
	q.fixDown(1, last-1)
	return result
}

func (q *cutPriorityQueue[A]) fixDown(m, n int) {
	k := m
	for n >= 2*k {
		j := 2 * k
		if j < n && q.lt(j, j+1) {
			j += 1
		}
		if !q.lt(k, j) {
			return
		}
		q.swap(k, j)
		k = j
	}
}

// Cut_PenaltyAndMerge merges two programs and computes their merge penalty. A program is represented as a *sorted* list of T.
//
// @tparam T Node type.
func Cut_PenaltyAndMerge[T any](
	l []rt.Tuple2[T, int],
	r []rt.Tuple2[T, int],
	penalty interface{ MergePenalty(lhsExclusivePenalty, rhsExclusivePenalty, sharedPenalty int) int },
	order func(a, b T) int,
) (int, []rt.Tuple2[T, int]) {
	leftPrice, rightPrice, sharedPrice := 0, 0, 0
	merged := make([]rt.Tuple2[T, int], 0, len(l)+len(r))

	// go: tail recursion written as a loop
	for len(l) > 0 && len(r) > 0 {
		x, y := l[0], r[0]
		comp := order(x.F1, y.F1)
		if comp == 0 {
			sharedPrice += x.F2
			merged = append(merged, x)
			l, r = l[1:], r[1:]
		} else if comp < 0 {
			leftPrice += x.F2
			merged = append(merged, x)
			l = l[1:]
		} else {
			rightPrice += y.F2
			merged = append(merged, y)
			r = r[1:]
		}
	}
	for _, x := range l {
		leftPrice += x.F2
		merged = append(merged, x)
	}
	for _, y := range r {
		rightPrice += y.F2
		merged = append(merged, y)
	}

	return penalty.MergePenalty(leftPrice, rightPrice, sharedPrice), merged
}

// Penalty specifies the penalty of merging two programs.
// A program is represented as a sorted list of nodes (elements of type T).
//
// To be used by the chopper, implementations of the trait use [[Vertices.Vertex]] as node type,
// which abstracts the smallest parts of a Viper program. See [[Vertices.Vertex]] for more details.
//
// @tparam T Node type.
type Penalty[T any] interface {
	Is_Penalty()

	// MergePenalty returns the penalty of merging two programs X and Y.
	//
	// We restrict that the penalty of merging two programs X and Y is a function that takes
	// the sums of penalties of the nodes: (1) only in X, (2) only in Y, and (3) in both X and Y.
	//
	// @param lhsExclusivePenalty Sum of the penalties of the nodes that are contained in X, but not in Y.
	// @param rhsExclusivePenalty Sum of the penalties of the nodes that are contained in Y, but not in X.
	// @param sharedPenalty       Sum of the penalties of the nodes that are contained in X and Y.
	// @return Penalty of merging X and Y. A merge with penalty <= 0 is always performed.
	MergePenalty(lhsExclusivePenalty, rhsExclusivePenalty, sharedPenalty int) int

	// Penalty returns penalty induced by a node `x`.
	Penalty(x T) int
}

// Penalty_ContravariantLift: contravariant map
func Penalty_ContravariantLift[T, S any](self Penalty[T], f func(S) T) Penalty[S] {
	return NewSumPenalty(self, func(x S) []T { return []T{f(x)} })
}

func Penalty_ContravariantSumLift[T, S any](self Penalty[T], f func(S) []T) Penalty[S] {
	return NewSumPenalty(self, f)
}

// PenaltyObjT implements default [[Penalty]] implementations, computing the penalty of merging two programs.
// A program is represented as a sorted list of nodes.
//
// To be used by the chopper, implementations of the trait use [[Vertices.Vertex]] as node type,
// which abstracts the smallest parts of a Viper program. See [[Vertices.Vertex]] for more details.
type PenaltyObjT struct {
	defaultPenaltyConfig *PenaltyConfig
}

var PenaltyObj = newPenaltyObjT()

func newPenaltyObjT() *PenaltyObjT {
	return &PenaltyObjT{
		defaultPenaltyConfig: NewPenaltyConfig(
			0, // method
			0, // methodSpec
			20, // function
			5, // functionSig
			10, // predicate
			2, // predicateSig
			1, // field
			1, // domainType
			1, // domainFunction
			5, // domainAxiom
			50, // sharedThreshold
		),
	}
}

// DefaultPenaltyConfig: default penalties for each subtype of [[Vertices.Vertex]].
// These values have been picked empirically.
//
// We deem unnecessary heap-dependent functions the most detrimental to Viper's performance.
// Followed by predicates with a body and domain axioms.
func (o *PenaltyObjT) DefaultPenaltyConfig() *PenaltyConfig { return o.defaultPenaltyConfig }

// SumPenalty is a utility class to lift penalties to different argument types.
type SumPenalty[T, R any] struct {
	p Penalty[R]
	f func(T) []R
}

func NewSumPenalty[T, R any](p Penalty[R], f func(T) []R) *SumPenalty[T, R] {
	return &SumPenalty[T, R]{p: p, f: f}
}

func (*SumPenalty[T, R]) Is_Penalty()    {}
func (*SumPenalty[T, R]) Is_SumPenalty() {}

func (s *SumPenalty[T, R]) Penalty(x T) int {
	return rt.FoldLeft(s.f(x), 0, func(sum int, y R) int { return sum + s.p.Penalty(y) })
}

func (s *SumPenalty[T, R]) MergePenalty(lhsExclusivePenalty, rhsExclusivePenalty, sharedPenalty int) int {
	return s.p.MergePenalty(lhsExclusivePenalty, rhsExclusivePenalty, sharedPenalty)
}

// PenaltyConfig defines the penalty for each subtype of [[Vertices.Vertex]].
// All instances of the same subtype of [[Vertices.Vertex]] are defined to have the same penalty.
// Additionally, defines the [[sharedThreshold]]. See [[DefaultImpl.mergePenalty]] for more details.
//
// Intuitively, a penalty quantifies how much we want a part of a Viper program to *not* be included in programs
// that do not depend on it.
//
// Intuitively, [[sharedThreshold]] quantifies the desired size variance of the programs returned by the chopper.
// A higher value can lead to individual program being much bigger than other programs.
// A lower value should lead to the programs having similar sizes *if possible*.
type PenaltyConfig struct {
	method          int
	methodSpec      int
	function        int
	functionSig     int
	predicate       int
	predicateSig    int
	field           int
	domainType      int
	domainFunction  int
	domainAxiom     int
	sharedThreshold int
}

func NewPenaltyConfig(
	method int,
	methodSpec int,
	function int,
	functionSig int,
	predicate int,
	predicateSig int,
	field int,
	domainType int,
	domainFunction int,
	domainAxiom int,
	sharedThreshold int,
) *PenaltyConfig {
	return &PenaltyConfig{
		method:          method,
		methodSpec:      methodSpec,
		function:        function,
		functionSig:     functionSig,
		predicate:       predicate,
		predicateSig:    predicateSig,
		field:           field,
		domainType:      domainType,
		domainFunction:  domainFunction,
		domainAxiom:     domainAxiom,
		sharedThreshold: sharedThreshold,
	}
}

func (c *PenaltyConfig) Method() int          { return c.method }
func (c *PenaltyConfig) MethodSpec() int      { return c.methodSpec }
func (c *PenaltyConfig) Function() int        { return c.function }
func (c *PenaltyConfig) FunctionSig() int     { return c.functionSig }
func (c *PenaltyConfig) Predicate() int       { return c.predicate }
func (c *PenaltyConfig) PredicateSig() int    { return c.predicateSig }
func (c *PenaltyConfig) Field() int           { return c.field }
func (c *PenaltyConfig) DomainType() int      { return c.domainType }
func (c *PenaltyConfig) DomainFunction() int  { return c.domainFunction }
func (c *PenaltyConfig) DomainAxiom() int     { return c.domainAxiom }
func (c *PenaltyConfig) SharedThreshold() int { return c.sharedThreshold }
func (*PenaltyConfig) ProductPrefix() string  { return "PenaltyConfig" }
func (c *PenaltyConfig) ProductElements() []any {
	return []any{
		c.method, c.methodSpec, c.function, c.functionSig, c.predicate, c.predicateSig, c.field,
		c.domainType, c.domainFunction, c.domainAxiom, c.sharedThreshold,
	}
}

type DefaultImpl interface {
	Penalty[Vertex]
	Is_DefaultImpl()
}

type DefaultImplBase struct {
	rt.SelfHolder
	conf *PenaltyConfig
}

type DefaultImplImpl struct{ DefaultImplBase }

func NewDefaultImpl(conf *PenaltyConfig) DefaultImpl {
	x := &DefaultImplImpl{}
	x.InitSelf(x)
	x.InitDefaultImpl(conf)
	return x
}

func (b *DefaultImplBase) InitDefaultImpl(conf *PenaltyConfig) { b.conf = conf }

func (*DefaultImplBase) Is_Penalty()     {}
func (*DefaultImplBase) Is_DefaultImpl() {}

func (b *DefaultImplBase) Penalty(xs Vertex) int {
	switch xs.(type) {
	case *Vertices_Method:
		return b.conf.Method()
	case *MethodSpec:
		return b.conf.MethodSpec()
	case *Vertices_Function:
		return b.conf.Function()
	case *FunctionSpec:
		return b.conf.FunctionSig()
	case *PredicateBody:
		return b.conf.Predicate()
	case *PredicateSig:
		return b.conf.PredicateSig()
	case *Vertices_Field:
		return b.conf.Field()
	case *Vertices_DomainType:
		return b.conf.DomainType()
	case *DomainFunction:
		return b.conf.DomainFunction()
	case *Vertices_DomainAxiom:
		return b.conf.DomainAxiom()
	case *AlwaysT:
		return 0
	}
	panic(rt.NewMatchError(xs))
}

// MergePenalty returns the default penalty of merging two programs X and Y.
// The implementation has been picked empirically.
//
// Defines that the penalty of merging two programs X and Y is
// the sum of the penalties of the nodes included in either X and Y multiplied by the
// sum of the penalties of the nodes included in both X and Y divided by [[conf.sharedThreshold]] (rounded to the next integer).
func (b *DefaultImplBase) MergePenalty(lhsExclusivePenalty, rhsExclusivePenalty, sharedPenalty int) int {
	return (lhsExclusivePenalty + rhsExclusivePenalty) *
		penaltyFloatToInt(float32(b.conf.SharedThreshold()+sharedPenalty)/float32(b.conf.SharedThreshold()))
}

// penaltyFloatToInt is Float.toInt: truncates towards zero, saturates, and maps NaN to 0
// (a custom PenaltyConfig may have sharedThreshold = 0).
func penaltyFloatToInt(f float32) int {
	switch {
	case f != f:
		return 0
	case f >= math.MaxInt32:
		return math.MaxInt32
	case f <= math.MinInt32:
		return math.MinInt32
	}
	return int(f)
}

type DefaultT struct {
	DefaultImplBase
	_ byte
}

var Default = newDefaultT()

func newDefaultT() *DefaultT {
	x := &DefaultT{}
	x.InitSelf(x)
	x.InitDefaultImpl(PenaltyObj.DefaultPenaltyConfig())
	return x
}

// DefaultWithoutForcedMergeT: same as [[Default]], but lifts any penalty <= 0 to 1.
type DefaultWithoutForcedMergeT struct {
	DefaultImplBase
	_ byte
}

// DefaultWithoutForcedMerge: same as [[Default]], but lifts any penalty <= 0 to 1.
var DefaultWithoutForcedMerge = newDefaultWithoutForcedMergeT()

func newDefaultWithoutForcedMergeT() *DefaultWithoutForcedMergeT {
	x := &DefaultWithoutForcedMergeT{}
	x.InitSelf(x)
	x.InitDefaultImpl(PenaltyObj.DefaultPenaltyConfig())
	return x
}

func (x *DefaultWithoutForcedMergeT) MergePenalty(lhsExclusivePenalty, rhsExclusivePenalty, sharedPenalty int) int {
	return max(x.DefaultImplBase.MergePenalty(lhsExclusivePenalty, rhsExclusivePenalty, sharedPenalty), 1)
}

// ViperGraph is a graph representation of a Viper program that enables us to use efficient algorithms to chop the program.
//
// numberOfNodes:  Number of nodes.
// importantNodes: Important nodes, i.e. nodes that must be included in one of the chopped programs.
// Vector is not sorted and may contain duplicates.
// edges:          Edges of the dependency graph. The graph contains an edge (i,j) iff `edges(i).contains(j)`.
// Every edges[i] is sorted in ascending order and free of duplicates (mutable.SortedSet[Int]).
// toVertex:       Map from node id's to their vertex representation.
// toVpr:          Function that takes a set of nodes and returns the corresponding Viper program.
type ViperGraph struct {
	numberOfNodes  int
	importantNodes []int
	edges          [][]int
	toVertex       func(int) Vertex
	toVpr          func(rt.Set[int]) *Program
}

func NewViperGraph(numberOfNodes int, importantNodes []int, edges [][]int, toVertex func(int) Vertex, toVpr func(rt.Set[int]) *Program) *ViperGraph {
	return &ViperGraph{numberOfNodes: numberOfNodes, importantNodes: importantNodes, edges: edges, toVertex: toVertex, toVpr: toVpr}
}

func (x *ViperGraph) NumberOfNodes() int         { return x.numberOfNodes }
func (x *ViperGraph) ImportantNodes() []int      { return x.importantNodes }
func (x *ViperGraph) Edges() [][]int             { return x.edges }
func (x *ViperGraph) ToVertex() func(int) Vertex { return x.toVertex }

func (x *ViperGraph) Unapply(nodes rt.Set[int]) rt.Option[*Program] {
	return rt.Some(x.toVpr(nodes))
}

// ViperGraphsObjT is the Scala object ViperGraphs. Its only member is
// `type Program = Set[Int]`, which is expanded to rt.Set[int] at use sites.
type ViperGraphsObjT struct{ _ byte }

// ViperGraphsObj is the singleton value of object ViperGraphs.
var ViperGraphsObj = &ViperGraphsObjT{}

// ViperGraphs is the trait ViperGraphs { this: Vertices with Edges => }.
type ViperGraphs interface {
	Is_ViperGraphs()
	// ToGraph transforms program into a graph with int nodes, which enable us to use faster algorithms.
	ToGraph(program *Program, selection rt.Option[func(Member) bool]) *ViperGraph
}

// ViperGraphs_ToGraph transforms program into a graph with int nodes, which enable us to use faster algorithms.
//
// pluginAware selects the implementation of the overridable member `dependencies` of the self type:
// PluginAwareEdges.dependencies if true, and Edges.dependencies otherwise.
func ViperGraphs_ToGraph(program *Program, selection rt.Option[func(Member) bool], pluginAware bool) *ViperGraph {
	dependencies := Edges_Dependencies
	if pluginAware {
		dependencies = PluginAwareEdges_Dependencies
	}

	vertexToId := rt.EmptyMap[Vertex, int]()
	N := 0

	id := func(v Vertex) int {
		return vertexToId.GetOrElse(v, func() int {
			idx := N
			N += 1
			vertexToId = vertexToId.Updated(v, idx)
			return idx
		})
	}

	members := program.Members()
	vertexEdges := rt.FlatMap(members, dependencies)
	edges := rt.Map1(vertexEdges, func(e rt.Tuple2[Vertex, Vertex]) rt.Tuple2[int, int] {
		l := id(e.F1)
		r := id(e.F2)
		return rt.T2(l, r)
	})
	selector := selection.GetOrElse(func() func(Member) bool {
		// Per default, the important nodes are all nodes with a proof obligation, i.e. methods, functions, and predicates.
		return func(m Member) bool {
			switch m.(type) {
			case *Method, *Function, *Predicate:
				return true
			default:
				return false
			}
		}
	})
	// The important nodes are all selected nodes
	importantNodes := rt.Map1(rt.Filter(members, selector), func(m Member) int { return id(Vertices_ToDefVertex(m)) })

	vertices := make([]Vertex, N)
	for _, e := range vertexToId.Entries() {
		vertices[e.F2] = e.F1
	}
	idToVertex := func(i int) Vertex { return vertices[i] }

	fastEdges := make([][]int, N)
	for _, e := range edges {
		l, r := e.F1, e.F2
		// mutable.SortedSet.add
		if at, found := slices.BinarySearch(fastEdges[l], r); !found {
			fastEdges[l] = slices.Insert(fastEdges[l], at, r)
		}
	}

	setOfVerticesToProgram := Vertices_Inverse(program)
	setOfIdsToProgram := func(set rt.Set[int]) *Program { return setOfVerticesToProgram(set.Map(idToVertex)) }

	return NewViperGraph(
		N,
		importantNodes,
		fastEdges,
		idToVertex,
		setOfIdsToProgram,
	)
}

// VerticesObjT is the Scala object Vertices.
type VerticesObjT struct{ _ byte }

// VerticesObj is the singleton value of object Vertices.
var VerticesObj = &VerticesObjT{}

// Vertex abstracts the smallest parts of a Viper program and provides necessary information to compute merge penalties.
// There are Vertex instances for each Viper member, except domains, which are split into domain types, functions, and axioms.
// Furthermore, Vertices.MethodSpec and Vertices.PredicateSig represent methods and predicates without body, respectively.
type Vertex interface {
	Is_Vertex()
	ProductPrefix() string
	ProductElements() []any
}

// MethodSpec represents a Viper method member without the body.
type MethodSpec struct{ methodName string;sourceVertex *sourceChopperNamedVertexOwner }

func NewMethodSpec(methodName string) *MethodSpec { return &MethodSpec{methodName: methodName} }

func (*MethodSpec) Is_Vertex()               {}
func (x *MethodSpec) MethodName() string     { return x.methodName }
func (*MethodSpec) ProductPrefix() string    { return "MethodSpec" }
func (x *MethodSpec) ProductElements() []any {if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper Vertex product"})};return []any{x.methodName}}

// Vertices_Method represents a Viper method member.
// The constructor is private[Vertices] in Scala.
type Vertices_Method struct{ methodName string;sourceVertex *sourceChopperNamedVertexOwner }

func NewVertices_Method(methodName string) *Vertices_Method {
	return &Vertices_Method{methodName: methodName}
}

func (*Vertices_Method) Is_Vertex()               {}
func (x *Vertices_Method) MethodName() string     { return x.methodName }
func (*Vertices_Method) ProductPrefix() string    { return "Method" }
func (x *Vertices_Method) ProductElements() []any {if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper Vertex product"})};return []any{x.methodName}}

// FunctionSpec represents a Viper function member without the body.
type FunctionSpec struct{ functionName string;sourceVertex *sourceChopperNamedVertexOwner }

func NewFunctionSpec(functionName string) *FunctionSpec {
	return &FunctionSpec{functionName: functionName}
}

func (*FunctionSpec) Is_Vertex()               {}
func (x *FunctionSpec) FunctionName() string   { return x.functionName }
func (*FunctionSpec) ProductPrefix() string    { return "FunctionSpec" }
func (x *FunctionSpec) ProductElements() []any {if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper Vertex product"})};return []any{x.functionName}}

// Vertices_Function represents a Viper function member.
// The constructor is private[Vertices] in Scala.
type Vertices_Function struct{ functionName string;sourceVertex *sourceChopperNamedVertexOwner }

func NewVertices_Function(functionName string) *Vertices_Function {
	return &Vertices_Function{functionName: functionName}
}

func (*Vertices_Function) Is_Vertex()               {}
func (x *Vertices_Function) FunctionName() string   { return x.functionName }
func (*Vertices_Function) ProductPrefix() string    { return "Function" }
func (x *Vertices_Function) ProductElements() []any {if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper Vertex product"})};return []any{x.functionName}}

// PredicateSig represents a Viper predicate member without the body.
type PredicateSig struct{ predicateName string;sourceVertex *sourceChopperNamedVertexOwner }

func NewPredicateSig(predicateName string) *PredicateSig {
	return &PredicateSig{predicateName: predicateName}
}

func (*PredicateSig) Is_Vertex()               {}
func (x *PredicateSig) PredicateName() string  { return x.predicateName }
func (*PredicateSig) ProductPrefix() string    { return "PredicateSig" }
func (x *PredicateSig) ProductElements() []any {if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper Vertex product"})};return []any{x.predicateName}}

// PredicateBody represents a Viper predicate member.
// The constructor is private[Vertices] in Scala.
type PredicateBody struct{ predicateName string;sourceVertex *sourceChopperNamedVertexOwner }

func NewPredicateBody(predicateName string) *PredicateBody {
	return &PredicateBody{predicateName: predicateName}
}

func (*PredicateBody) Is_Vertex()               {}
func (x *PredicateBody) PredicateName() string  { return x.predicateName }
func (*PredicateBody) ProductPrefix() string    { return "PredicateBody" }
func (x *PredicateBody) ProductElements() []any {if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper Vertex product"})};return []any{x.predicateName}}

// Vertices_Field represents a Viper field member.
type Vertices_Field struct{ fieldName string;sourceVertex *sourceChopperNamedVertexOwner }

func NewVertices_Field(fieldName string) *Vertices_Field {
	return &Vertices_Field{fieldName: fieldName}
}

func (*Vertices_Field) Is_Vertex()               {}
func (x *Vertices_Field) FieldName() string      { return x.fieldName }
func (*Vertices_Field) ProductPrefix() string    { return "Field" }
func (x *Vertices_Field) ProductElements() []any {if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper Vertex product"})};return []any{x.fieldName}}

// DomainFunction represents a Viper domain function declaration.
type DomainFunction struct{ funcName string;sourceVertex *sourceChopperNamedVertexOwner }

func NewDomainFunction(funcName string) *DomainFunction {
	return &DomainFunction{funcName: funcName}
}

func (*DomainFunction) Is_Vertex()               {}
func (x *DomainFunction) FuncName() string       { return x.funcName }
func (*DomainFunction) ProductPrefix() string    { return "DomainFunction" }
func (x *DomainFunction) ProductElements() []any {if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper Vertex product"})};return []any{x.funcName}}

// Vertices_DomainAxiom represents a Viper domain axiom declaration.
type Vertices_DomainAxiom struct {
	v DomainAxiom
	d *Domain
 sourceVertex *sourceChopperAxiomVertexOwner
}

func NewVertices_DomainAxiom(v DomainAxiom, d *Domain) *Vertices_DomainAxiom {
	return &Vertices_DomainAxiom{v: v, d: d}
}

func (*Vertices_DomainAxiom) Is_Vertex()               {}
func (x *Vertices_DomainAxiom) V() DomainAxiom         { return x.v }
func (x *Vertices_DomainAxiom) D() *Domain             { return x.d }
func (*Vertices_DomainAxiom) ProductPrefix() string    { return "DomainAxiom" }
func (x *Vertices_DomainAxiom) ProductElements() []any { if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper DomainAxiom product"})};return []any{x.v, x.d} }

// Vertices_DomainType represents a Viper domain type declaration.
type Vertices_DomainType struct{ v *DomainType;sourceVertex *sourceChopperDomainVertexOwner }

func NewVertices_DomainType(v *DomainType) *Vertices_DomainType {
	return &Vertices_DomainType{v: v}
}

func (*Vertices_DomainType) Is_Vertex()               {}
func (x *Vertices_DomainType) V() *DomainType         { return x.v }
func (*Vertices_DomainType) ProductPrefix() string    { return "DomainType" }
func (x *Vertices_DomainType) ProductElements() []any {if x.sourceVertex!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper DomainType product"})};return []any{x.v}}

// AlwaysT represents a dependency that must be included in all programs.
// If something always has to be included, then it is a dependency of Always
type AlwaysT struct{ _ byte }

// Always is the singleton value of case object Vertices.Always.
var Always = &AlwaysT{}

func (*AlwaysT) Is_Vertex()             {}
func (*AlwaysT) ProductPrefix() string  { return "Always" }
func (*AlwaysT) ProductElements() []any { return nil }

// the creation of the following vertices has special cases and should not happen outside of the Vertex object

// MethodObjT is the companion object Vertices.Method.
type MethodObjT struct{ _ byte }

var MethodObj = &MethodObjT{}

// Apply is private[Vertices] in Scala.
func (*MethodObjT) Apply(methodName string) *Vertices_Method { return NewVertices_Method(methodName) }

// PredicateBodyObjT is the companion object Vertices.PredicateBody.
type PredicateBodyObjT struct{ _ byte }

var PredicateBodyObj = &PredicateBodyObjT{}

// Apply is private[Vertices] in Scala.
func (*PredicateBodyObjT) Apply(predicateName string) *PredicateBody {
	return NewPredicateBody(predicateName)
}

// FunctionObjT is the companion object Vertices.Function.
type FunctionObjT struct{ _ byte }

var FunctionObj = &FunctionObjT{}

// Apply is private[Vertices] in Scala.
func (*FunctionObjT) Apply(functionName string) *Vertices_Function {
	return NewVertices_Function(functionName)
}

// UnsafeGetPredicateBody is only allowed to be called in the following cases:
//  1. applying Vertices.toDefVertex to the predicate referenced by `predicateName` returns a Vertices.PredicateBody instance.
//  2. The result is used as the target of a dependency.
func (*VerticesObjT) UnsafeGetPredicateBody(predicateName string) *PredicateBody {
	return PredicateBodyObj.Apply(predicateName)
}

// UnsafeGetFunction is only allowed to be called in the following cases:
//  1. applying Vertices.toDefVertex to the function referenced by `functionName` returns a Vertices.Function instance.
//  2. The result is used as the target of a dependency.
func (*VerticesObjT) UnsafeGetFunction(functionName string) *Vertices_Function {
	return FunctionObj.Apply(functionName)
}

// Vertices is the trait Vertices.
type Vertices interface {
	Is_Vertices()
	ToDefVertex(m Member) Vertex
	ToUseVertex(m Member) Vertex
	// Inverse returns the subprogram induced by the set of vertices.
	Inverse(program *Program) func(rt.Set[Vertex]) *Program
}

func Vertices_ToDefVertex(m Member) Vertex {
	switch m := m.(type) {
	case *Method:
		return MethodObj.Apply(m.Name())
	case *Predicate:
		return PredicateBodyObj.Apply(m.Name())
	case *Function:
		return FunctionObj.Apply(m.Name())
	case *Field:
		return NewVertices_Field(m.Name())
	case *Domain:
		return NewVertices_DomainType(DomainTypeObj.Apply(m, rt.MapOf(rt.Zip(m.TypVars(), rt.Up[Type](m.TypVars()))...)))
	case ExtensionMember:
		panic(rt.NewIllegalArgumentException(
			"The chopper does not support nodes introduced by Viper plugins." +
				"Apply the chopper to the result of SilverPlugin.beforeVerify."))
	default:
		panic(rt.NewMatchError(m))
	}
}

func Vertices_ToUseVertex(m Member) Vertex {
	switch m := m.(type) {
	case *Method:
		return NewMethodSpec(m.Name())
	case *Function:
		return NewFunctionSpec(m.Name())
	case *Predicate:
		return NewPredicateSig(m.Name())
	case *Field:
		return NewVertices_Field(m.Name())
	case *Domain:
		return NewVertices_DomainType(DomainTypeObj.Apply(m, rt.MapOf(rt.Zip(m.TypVars(), rt.Up[Type](m.TypVars()))...)))
	case ExtensionMember:
		panic(rt.NewIllegalArgumentException(
			"The chopper does not support nodes introduced by Viper plugins." +
				"Apply the chopper to the result of SilverPlugin.beforeVerify."))
	default:
		panic(rt.NewMatchError(m))
	}
}

// Vertices_Inverse returns the subprogram induced by the set of vertices.
func Vertices_Inverse(program *Program) func(rt.Set[Vertex]) *Program {
	methodTable := rt.MapOf(rt.Map1(program.Methods(), func(n *Method) rt.Tuple2[string, *Method] { return rt.T2(n.Name(), n) })...)
	functionTable := rt.MapOf(rt.Map1(program.Functions(), func(n *Function) rt.Tuple2[string, *Function] { return rt.T2(n.Name(), n) })...)
	predicateTable := rt.MapOf(rt.Map1(program.Predicates(), func(n *Predicate) rt.Tuple2[string, *Predicate] { return rt.T2(n.Name(), n) })...)
	fieldTable := rt.MapOf(rt.Map1(program.Fields(), func(n *Field) rt.Tuple2[string, *Field] { return rt.T2(n.Name(), n) })...)
	domainTable := rt.MapOf(rt.Map1(program.Domains(), func(n *Domain) rt.Tuple2[string, *Domain] { return rt.T2(n.Name(), n) })...)
	domainFunctionTable := rt.MapOf(rt.FlatMap(program.Domains(), func(d *Domain) []rt.Tuple2[string, rt.Tuple2[*DomainFunc, *Domain]] {
		return rt.Map1(d.Functions(), func(f *DomainFunc) rt.Tuple2[string, rt.Tuple2[*DomainFunc, *Domain]] {
			return rt.T2(f.Name(), rt.T2(f, d))
		})
	})...)

	return func(vertices rt.Set[Vertex]) *Program {
		// `vertices.collect` is Set.collect: its result is a Set, i.e. free of duplicates.
		vs := vertices.ToSeq()

		var methods []*Method
		{
			ms := rt.SetOf(rt.Collect(vs, func(v Vertex) (*Method, bool) {
				if v, ok := v.(*Vertices_Method); ok {
					return methodTable.Apply(v.MethodName()), true
				}
				return nil, false
			})...)
			stubs := rt.SetOf(rt.Collect(vs, func(v Vertex) (*Method, bool) {
				if v, ok := v.(*MethodSpec); ok {
					m := methodTable.Apply(v.MethodName())
					return NewMethod(m.name, m.formalArgs, m.formalReturns, m.pres, m.posts, rt.None[*Seqn](), m.Pos(), m.Info(), m.ErrT()), true
				}
				return nil, false
			})...)
			filteredStubs := stubs.Filter(func(stub *Method) bool {
				return !ms.Exists(func(x *Method) bool { return x.Name() == stub.Name() })
			})
			methods = ms.Union(filteredStubs).ToSeq()
		}
		var funcs []*Function
		{
			fs := rt.SetOf(rt.Collect(vs, func(v Vertex) (*Function, bool) {
				if v, ok := v.(*Vertices_Function); ok {
					return functionTable.Apply(v.FunctionName()), true
				}
				return nil, false
			})...).ToSeq()
			stubs := rt.SetOf(rt.Collect(vs, func(v Vertex) (*Function, bool) {
				if v, ok := v.(*FunctionSpec); ok {
					f := functionTable.Apply(v.FunctionName())
					return NewFunction(f.name, f.formalArgs, f.typ, f.pres, f.posts, rt.None[Exp](), f.Pos(), f.Info(), f.ErrT()), true
				}
				return nil, false
			})...).ToSeq()
			filteredStubs := rt.FilterNot(stubs, func(stub *Function) bool {
				return rt.Exists(fs, func(x *Function) bool { return x.Name() == stub.Name() })
			})
			funcs = rt.Concat(fs, filteredStubs)
		}
		var preds []*Predicate
		{
			psigs := rt.SetOf(rt.Collect(vs, func(v Vertex) (*Predicate, bool) {
				if v, ok := v.(*PredicateSig); ok {
					p := predicateTable.Apply(v.PredicateName())
					return NewPredicate(p.name, p.formalArgs, rt.None[Exp](), p.Pos(), p.Info(), p.ErrT()), true
				}
				return nil, false
			})...).ToSeq()
			pbodies := rt.SetOf(rt.Collect(vs, func(v Vertex) (*Predicate, bool) {
				if v, ok := v.(*PredicateBody); ok {
					return predicateTable.Apply(v.PredicateName()), true
				}
				return nil, false
			})...).ToSeq()
			filteredSigs := rt.FilterNot(psigs, func(sig *Predicate) bool {
				return rt.Exists(pbodies, func(x *Predicate) bool { return x.Name() == sig.Name() })
			})
			preds = rt.Concat(pbodies, filteredSigs)
		}
		fields := rt.SetOf(rt.Collect(vs, func(v Vertex) (*Field, bool) {
			if v, ok := v.(*Vertices_Field); ok {
				return fieldTable.Apply(v.FieldName()), true
			}
			return nil, false
		})...).ToSeq()
		var domains []*Domain
		{
			// groupMap(_._2)(_._1)
			fs := rt.GroupBy(rt.SetOf(rt.Collect(vs, func(v Vertex) (rt.Tuple2[*DomainFunc, *Domain], bool) {
				if v, ok := v.(*DomainFunction); ok {
					return domainFunctionTable.Apply(v.FuncName()), true
				}
				return rt.Tuple2[*DomainFunc, *Domain]{}, false
			})...).ToSeq(), func(t rt.Tuple2[*DomainFunc, *Domain]) *Domain {
				return t.F2
			}).MapValues(func(ts []rt.Tuple2[*DomainFunc, *Domain]) []*DomainFunc {
				return rt.Map1(ts, func(t rt.Tuple2[*DomainFunc, *Domain]) *DomainFunc { return t.F1 })
			})
			// groupMap(_._2)(_._1)
			as := rt.GroupBy(rt.SetOf(rt.Collect(vs, func(v Vertex) (rt.Tuple2[DomainAxiom, *Domain], bool) {
				if v, ok := v.(*Vertices_DomainAxiom); ok {
					return rt.T2(v.V(), v.D()), true
				}
				return rt.Tuple2[DomainAxiom, *Domain]{}, false
			})...).ToSeq(), func(t rt.Tuple2[DomainAxiom, *Domain]) *Domain {
				return t.F2
			}).MapValues(func(ts []rt.Tuple2[DomainAxiom, *Domain]) []DomainAxiom {
				return rt.Map1(ts, func(t rt.Tuple2[DomainAxiom, *Domain]) DomainAxiom { return t.F1 })
			})
			ds := rt.SetOf(rt.Collect(vs, func(v Vertex) (*Domain, bool) {
				if v, ok := v.(*Vertices_DomainType); ok {
					return domainTable.Apply(v.V().DomainName()), true
				}
				return nil, false
			})...).ToSeq()
			totalDs := rt.Distinct(rt.Concat(ds, fs.Keys(), as.Keys()))

			domains = rt.Map1(totalDs, func(d *Domain) *Domain {
				return NewDomain(
					d.name,
					fs.GetOrElse(d, func() []*DomainFunc { return nil }),
					as.GetOrElse(d, func() []DomainAxiom { return nil }),
					d.typVars,
					d.interpretations,
					d.Pos(), d.Info(), d.ErrT(),
				)
			})
		}

		return NewProgram(
			domains,
			fields,
			funcs,
			preds,
			methods,
			program.Extensions(),
			program.Pos(), program.Info(), program.ErrT(),
		)
	}
}

// EdgesObjT is the Scala object Edges. Its only member is the simple edge of a graph,
// `type Edge[T] = (T, T)`, which is expanded to rt.Tuple2[T, T] at use sites.
type EdgesObjT struct{ _ byte }

// EdgesObj is the singleton value of object Edges.
var EdgesObj = &EdgesObjT{}

// Edges is the trait Edges { this: Vertices => }.
type Edges interface {
	Is_Edges()
	// Dependencies returns all dependencies induced by a member.
	// The result is an unsorted sequence of edges.
	// The edges are sorted at a later point, after the translation to int nodes (where it is cheaper).
	Dependencies(member Member) []rt.Tuple2[Vertex, Vertex]
	// DependenciesToChildren (protected) returns edges from `nodeVertex` to all children of `node` that are usages.
	DependenciesToChildren(node Node, nodeVertex Vertex) []rt.Tuple2[Vertex, Vertex]
	// Usages returns all entities referenced in the subtree of node `n`.
	Usages(n Node) []Vertex
	// DirectUsages (protected) returns all entities referenced in the argument node.
	DirectUsages() rt.PF[Node, []Vertex]
}

// Edges_Dependencies returns all dependencies induced by a member.
// The result is an unsorted sequence of edges.
// The edges are sorted at a later point, after the translation to int nodes (where it is cheaper).
func Edges_Dependencies(member Member) []rt.Tuple2[Vertex, Vertex] {
	defVertex := Vertices_ToDefVertex(member)
	useVertex := Vertices_ToUseVertex(member)

	// dependenciesToChildren(_, useVertex)
	useDependencies := func(n Node) []rt.Tuple2[Vertex, Vertex] { return Edges_DependenciesToChildren(n, useVertex) }

	var usageDependencies []rt.Tuple2[Vertex, Vertex]
	switch m := member.(type) {
	case *Method:
		usageDependencies = rt.Concat(
			Edges_DependenciesToChildren(member, defVertex),
			rt.FlatMap(rt.Concat(rt.Up[Node](m.Pres()), rt.Up[Node](m.Posts()), rt.Up[Node](m.FormalArgs()), rt.Up[Node](m.FormalReturns())), useDependencies),
		)

	case *Predicate:
		usageDependencies = rt.Concat(
			Edges_DependenciesToChildren(member, defVertex),
			rt.FlatMap(rt.Up[Node](m.FormalArgs()), useDependencies),
		)

	case *Function:
        // Chopper.scala875–880: evaluate the two dependency operands
        // first, before the AnnotationInfo partial-function guard.
        definitionDependencies := Edges_DependenciesToChildren(member, defVertex)
        // `++ f.result` appends the elements of the node, because Node extends Iterable[Node].
        signatureDependencies := rt.FlatMap(rt.Concat(rt.Up[Node](m.Pres()), rt.Up[Node](m.Posts()), rt.Up[Node](m.FormalArgs()), m.Result().Iterator()), useDependencies)
        definitionAndSignature := rt.Concat(definitionDependencies, signatureDependencies)
		var useToDef []rt.Tuple2[Vertex, Vertex]
		if ai, ok := Info_GetUniqueInfo[*AnnotationInfo](m.Info()).Unpack(); ok && AnnotationInfo_Contains(ai, "opaque") {
			useToDef = nil
		} else {
			useToDef = []rt.Tuple2[Vertex, Vertex]{rt.T2(useVertex, defVertex)} // for non opaque functions, a use dependency is a def dependency
		}
		usageDependencies = rt.Concat(definitionAndSignature, useToDef)

	case *Field:
		usageDependencies = Edges_DependenciesToChildren(member, defVertex)

	case *Domain:
		d := m
		usageDependencies = rt.Concat(
			rt.FlatMap(d.Axioms(), func(ax DomainAxiom) []rt.Tuple2[Vertex, Vertex] {
				// usages of the domain containing the axiom are removed
				removeAxiomDomain := func(x []Vertex) []Vertex {
					return rt.Filter(x, func(v Vertex) bool {
						switch v := v.(type) {
						case *Vertices_DomainType:
							return v.V().DomainName() != d.Name()
						default:
							return true
						}
					})
				}

				var mid Vertex = NewVertices_DomainAxiom(ax, d)
				dependenciesFromAxiom := Edges_DependenciesToChildren(ax.Exp(), mid)
				var dependenciesToAxiom []rt.Tuple2[Vertex, Vertex]
				{
					// All uses outside of quantified expressions and uses in triggers
					// depend on the axiom.
					outsideQuantifiers := rt.Flatten(Visitor.DeepCollect[Node, []Vertex]([]Node{ax.Exp()}, func(n Node) []Node {
						switch x := n.(type) {
						case QuantifiedExp:
							return nil
						default:
							return Nodes.Subnodes(x)
						}
					}, Edges_DirectUsages()))

					fromQuantifier := func(triggers []*Trigger, qexp QuantifiedExp) []Vertex {
						triggerUsages := rt.Map1(triggers, func(t *Trigger) []Vertex { return Edges_Usages(t) })
						if rt.Exists(triggerUsages, func(us []Vertex) bool { return len(us) == 0 }) {
							// if there is a trigger w/o usages, we are conservative and
							// use all usages occurring in the quantified expression
							return Edges_Usages(qexp)
						} else {
							return rt.Flatten(triggerUsages)
						}
					}

					fromQuantifiers := rt.Flatten(Node_DeepCollect[[]Vertex](ax.Exp(), func(n Node) ([]Vertex, bool) {
						switch x := n.(type) {
						case *Forall:
							return fromQuantifier(x.Triggers(), x), true
						case *Exists:
							return fromQuantifier(x.Triggers(), x), true
						default:
							return nil, false
						}
					}))

					dependenciesToAxiom = rt.Map1(removeAxiomDomain(rt.Concat(outsideQuantifiers, fromQuantifiers)), func(v Vertex) rt.Tuple2[Vertex, Vertex] {
						return rt.T2(v, mid)
					})
				}

				return rt.Concat(dependenciesFromAxiom, dependenciesToAxiom)
			}),
			rt.FlatMap(d.Functions(), func(f *DomainFunc) []rt.Tuple2[Vertex, Vertex] {
				return Edges_DependenciesToChildren(f, NewDomainFunction(f.Name()))
			}),
		)

	default:
		usageDependencies = nil
	}
	// to ensure that nodes that depend on Vertex.Always are indeed always included
	alwaysDependencies := []rt.Tuple2[Vertex, Vertex]{
		rt.T2[Vertex, Vertex](defVertex, Always),
		rt.T2[Vertex, Vertex](useVertex, Always),
	}

	return rt.Concat(usageDependencies, alwaysDependencies)
}

// Edges_DependenciesToChildren returns edges from `nodeVertex` to all children of `node` that are usages.
func Edges_DependenciesToChildren(node Node, nodeVertex Vertex) []rt.Tuple2[Vertex, Vertex] {
	return rt.Map1(Edges_Usages(node), func(v Vertex) rt.Tuple2[Vertex, Vertex] { return rt.T2(nodeVertex, v) })
}

// Edges_Usages returns all entities referenced in the subtree of node `n`.
// May only be used as the target of a dependency.
// The result is an unsorted sequence of vertices.
// The vertices are never sorted, and duplicates are fine.
// Note that they are sorted indirectly when the edges are sorted.
func Edges_Usages(n Node) []Vertex {
	return rt.Flatten(Node_DeepCollect[[]Vertex](n, Edges_DirectUsages()))
}

// Edges_DirectUsages returns all entities referenced in the argument node.
// May only be used as the target of a dependency.
// The result is an unsorted sequence of vertices, which
// may contain duplicates.
// Note that they are sorted indirectly when the edges are sorted.
func Edges_DirectUsages() rt.PF[Node, []Vertex] {
	var usagesInType func(t Type) []Type
	usagesInType = func(t Type) []Type {
		var arguments []Type
		switch t := t.(type) {
		case GenericType:
			arguments = rt.FlatMap(t.TypeArguments(), usagesInType)
		default:
			arguments = nil
		}
		return rt.Prepend(t, arguments)
	}

	return func(n Node) ([]Vertex, bool) {
		switch n := n.(type) {
		case *MethodCall:
			return []Vertex{NewMethodSpec(n.MethodName())}, true
		// The call is fine because the result is used as the target of a dependency.
		case *FuncApp:
			if ai, ok := Info_GetUniqueInfo[*AnnotationInfo](n.Info()).Unpack(); ok && AnnotationInfo_Contains(ai, "reveal") {
				return []Vertex{VerticesObj.UnsafeGetFunction(n.Funcname())}, true
			}
			return []Vertex{NewFunctionSpec(n.Funcname())}, true
		case *DomainFuncApp:
			return []Vertex{NewDomainFunction(n.Funcname())}, true
		case *BackendFuncApp:
			return []Vertex{NewDomainFunction(n.Funcname())}, true
		case *PredicateAccess:
			return []Vertex{NewPredicateSig(n.PredicateName())}, true
		// The call is fine because the result is used as the target of a dependency.
		case *Unfold:
			return []Vertex{VerticesObj.UnsafeGetPredicateBody(rt.As[*PredicateAccess](n.Acc().Loc()).PredicateName())}, true
		case *Fold:
			return []Vertex{VerticesObj.UnsafeGetPredicateBody(rt.As[*PredicateAccess](n.Acc().Loc()).PredicateName())}, true
		case *Unfolding:
			return []Vertex{VerticesObj.UnsafeGetPredicateBody(rt.As[*PredicateAccess](n.Acc().Loc()).PredicateName())}, true
		case *FieldAccess:
			return []Vertex{NewVertices_Field(n.Field().Name())}, true
		case Type:
			return rt.Collect(usagesInType(n), func(t Type) (Vertex, bool) {
				if t, ok := t.(*DomainType); ok {
					return NewVertices_DomainType(t), true
				}
				return nil, false
			}), true
		default:
			return nil, false
		}
	}
}


// PluginAwareEdges extends the chopper's dependency computation to add artificial dependencies for domains ending in 'WellFoundedOrder',
// their axioms, and subexpressions.
// These artificial dependencies ensure that these axioms are retained by the chopper, which is necessary
// to ensure successful verification of the chopped program because these axioms define well-founded orders
// via "bounded" and "decreasing" functions. Without these artificial dependencies, the chopper would remove
// these axioms as the decreases measures do not explicitly depend on, i.e., call these domain functions.
type PluginAwareEdges interface {
	Edges
	Is_PluginAwareEdges()
	// Dependencies overrides Edges.dependencies.
	Dependencies(member Member) []rt.Tuple2[Vertex, Vertex]
}

// PluginAwareEdges_Dependencies is the override of Edges.dependencies in PluginAwareEdges.
func PluginAwareEdges_Dependencies(member Member) []rt.Tuple2[Vertex, Vertex] {
	if d, ok := member.(*Domain); ok && strings.HasSuffix(d.Name(), TerminationPluginConstants.WellFoundedOrderDomainName()) {
		defVertex := Vertices_ToDefVertex(member)
		useVertex := Vertices_ToUseVertex(member)

		var usageDependencies []rt.Tuple2[Vertex, Vertex]
		{
			// If we are computing dependencies before the termination plugin has run, then
			// we conservatively include all domains that define well founded orders for
			// termination checking, given that, at this point, there is no explicit dependency between
			// the expressions in the termination measure and the "bounded" and "decreasing" functions defined
			// in the domains that establish a well-founded order, and these domains end up being removed,
			// leading to errors.
			domainVertex := Vertices_ToDefVertex(d)
			axiomDeps := rt.FlatMap(d.Axioms(), func(ax DomainAxiom) []rt.Tuple2[Vertex, Vertex] {
				var axVertex Vertex = NewVertices_DomainAxiom(ax, d)
				dependenciesOfAxiom := Edges_DependenciesToChildren(ax.Exp(), axVertex)
				dependenciesToAxiom := []rt.Tuple2[Vertex, Vertex]{rt.T2(domainVertex, axVertex)}
				return rt.Concat(dependenciesOfAxiom, dependenciesToAxiom)
			})
			funcDeps := rt.FlatMap(d.Functions(), func(f *DomainFunc) []rt.Tuple2[Vertex, Vertex] {
				var fVertex Vertex = NewDomainFunction(f.Name())
				dependenciesOfFunction := Edges_DependenciesToChildren(f, fVertex)
				dependenciesToFunction := []rt.Tuple2[Vertex, Vertex]{rt.T2(domainVertex, fVertex)}
				return rt.Concat(dependenciesOfFunction, dependenciesToFunction)
			})
			usageDependencies = rt.Prepend(rt.T2[Vertex, Vertex](Always, domainVertex), rt.Concat(axiomDeps, funcDeps))
		}
		// to ensure that nodes that depend on Vertex.Always are indeed always included
		alwaysDependencies := []rt.Tuple2[Vertex, Vertex]{
			rt.T2[Vertex, Vertex](defVertex, Always),
			rt.T2[Vertex, Vertex](useVertex, Always),
		}
		return rt.Concat(usageDependencies, alwaysDependencies)
	}
	return Edges_Dependencies(member)
}
// SCCObj contains the ordering used for int-valued components.
type SCCObjT struct{ _ byte }
var SCCObj = &SCCObjT{}

func (*SCCObjT) OrderingIntComponent() func(*Component[int], *Component[int]) int {
	return func(a, b *Component[int]) int { return cmp.Compare(a.proxy, b.proxy) }
}

// Strongly connected component.
//
// @param nodes Nodes of the strongly connected component.
// @tparam T Node Type.
type Component[T any] struct {
 sourceChopper *sourceChopperComponentOwner[T]
	nodes []T
	proxy T
}

func NewComponent[T any](nodes []T) *Component[T] {
	if len(nodes) == 0 { panic(rt.NewNoSuchElementException("head of empty iterator")) }
	return &Component[T]{nodes: nodes, proxy: nodes[0]}
}
func (c *Component[T]) Nodes() []T { return c.nodes }
func (c *Component[T]) Proxy() T { return c.proxy }
func (*Component[T]) Is_Component() {}
func (*Component[T]) ProductPrefix() string { return "Component" }
func (c *Component[T]) ProductElements() []any {if c.sourceChopper!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Chopper Component product"})};return []any{c.nodes}}

// Implements Tarjan's strongly connected component algorithm.
// We use our own implementation instead of the jgrapht library
// because this implementation has been optimized
// for graphs with int nodes that are within a tightly bounded range.
//
// For instance, edges are represented as arrays of sorted sets,
// where the edge (i,j) is contained in the graph if the sorted set at index i contains j.
type SCC interface {
	FastComponents(int, [][]int) []*Component[int]
	FastCompute(int, [][]int) ([]*Component[int], func(int) *Component[int], [][]*Component[int])
}

func (c *chopperLikeBase) FastComponents(n int, edges [][]int) []*Component[int] {
	return sccFastComponents(n, edges)
}

func (c *chopperLikeBase) FastCompute(n int, edges [][]int) ([]*Component[int], func(int) *Component[int], [][]*Component[int]) {
	return SCC_FastCompute(n, edges)
}

// Computes the strongly connected components of a graph using Tarjan's algorithm.
//
// @param N     Number of vertices in the graph.
// @param edges Edges of the graph.
// @return Vector containing the strongly connected components of the graph.
func sccFastComponents(n int, edges [][]int) []*Component[int] {
	index := 0
	var stack []int
	visited := make([]bool, n)
	indices := make([]int, n)
	lowLinks := make([]int, n)
	onStack := make([]bool, n)
	var components []*Component[int]

	var strongConnect func(int)
	strongConnect = func(currentNode int) {
		// set values for the current node
		visited[currentNode] = true
		indices[currentNode] = index
		lowLinks[currentNode] = index
		index++
		stack = append(stack, currentNode)
		onStack[currentNode] = true

		for _, successor := range edges[currentNode] {
			if !visited[successor] {
				// if a successor has not been visited yet, compute its lowLink (recursively)
				strongConnect(successor)
				lowLinks[currentNode] = min(lowLinks[currentNode], lowLinks[successor])
			} else if onStack[successor] {
				// if successor is already on the stack, it is part of the current component
				lowLinks[currentNode] = min(lowLinks[currentNode], indices[successor])
			}
		}
		// if v is a root node, create new component from stack
		if lowLinks[currentNode] == indices[currentNode] {
			var component []int
			for {
				curr := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[curr] = false
				component = append(component, curr)
				if curr == currentNode { break }
			}
			// Scala prepends each pop, so the root is the first element.
			slices.Reverse(component)
			components = append(components, NewComponent(component))
		}
	}
	// perform algorithm on all vertices
	for v := 0; v < n; v++ {
		if !visited[v] { strongConnect(v) }
	}
	slices.Reverse(components)
	return components
}

// Computes the strongly connected components of a graph using Tarjan's algorithm.
//
// @param N     Number of vertices in the graph.
// @param edges Edges of the graph.
// @return
// _1 : Vector containing the strongly connected components of the graph.
// _2 : Mapping from node ids to the component that the node is contained in.
// _3 : Edges between the components in the graph. This induced graph on components is acyclic.
func SCC_FastCompute(n int, edges [][]int) ([]*Component[int], func(int) *Component[int], [][]*Component[int]) {
	cs := sccFastComponents(n, edges)
	idToComponent := make([]*Component[int], n)
	for _, c := range cs {
		for _, v := range c.nodes { idToComponent[v] = c }
	}
	csEdges := make([][]*Component[int], n)
	for l := 0; l < n; l++ {
		for _, r := range edges[l] {
			cl, cr := idToComponent[l], idToComponent[r]
			if cl != nil && cr != nil && cl.proxy != cr.proxy {
				csEdges[cl.proxy] = append(csEdges[cl.proxy], cr)
			}
		}
	}
	for i, es := range csEdges {
		slices.SortFunc(es, SCCObj.OrderingIntComponent())
		csEdges[i] = slices.CompactFunc(es, func(a, b *Component[int]) bool { return a.proxy == b.proxy })
	}

	//// safety check, usually commented out
	// val onStack = Array.ofDim[Boolean](N)
	// val checkedCycles = Array.ofDim[Boolean](N)
	// def noCycle(x: Int): Unit = {
	//   assert(!onStack(x), "found cycle, but expected none.")
	//   if (!checkedCycles(x)) {
	//     checkedCycles(x) = true; onStack(x) = true
	//     for (y <- csEdges(x)) { noCycle(y.proxy) }
	//     onStack(x) = false
	//   }
	// }
	// for (idx <- 0 until N) noCycle(idToComponent(idx).proxy)

	return cs, func(id int) *Component[int] { return idToComponent[id] }, csEdges
}

// Computes the strongly connected components of a graph using Tarjan's algorithm.
//
// @param nodes Nodes of the graph.
// @param edges Edges of the graph.
// @tparam T    Node Type.
// @return Vector containing the strongly connected components of the graph.
func SCC_Components[T any](self SCC, nodes []T, edges []rt.Tuple2[T, T]) []*Component[T] {
	n, idEdges, _, rev := SCC_ToFastGraph(self, nodes, edges)
	return rt.Map1(self.FastComponents(n, idEdges), func(c *Component[int]) *Component[T] {
		return NewComponent(rt.Map1(c.nodes, rev))
	})
}

// Computes the strongly connected components of a graph using Tarjan's algorithm.
//
// @param nodes Nodes of the graph.
// @param edges Edges of the graph.
// @tparam T    Node Type.
// @return
// _1 : Vector containing the strongly connected components of the graph.
// _2 : Mapping from nodes to the component that the node is contained in.
// _3 : Edges between the components in the graph. This induced graph on components is acyclic.
func SCC_Compute[T any](self SCC, nodes []T, edges []rt.Tuple2[T, T]) ([]*Component[T], rt.Map[T, *Component[T]], []rt.Tuple2[*Component[T], *Component[T]]) {
	cs := SCC_Components(self, nodes, edges)
	var inv rt.Map[T, *Component[T]]
	for _, c := range cs {
		for _, node := range c.nodes { inv = inv.Updated(node, c) }
	}
	seen := rt.EmptySet[rt.Tuple2[*Component[T], *Component[T]]]()
	var cgraph []rt.Tuple2[*Component[T], *Component[T]]
	for _, edge := range edges {
		l, r := inv.Apply(edge.F1), inv.Apply(edge.F2)
		if !rt.Equal(l, r) {
			e := rt.T2(l, r)
			if !seen.Contains(e) {
				seen = seen.Plus(e)
				cgraph = append(cgraph, e)
			}
		}
	}
	return cs, inv, cgraph
}

// Translates a graph to a graph on node ids.
//
// @param nodes Nodes of the graph.
// @param edges Edges of the graph. The graph contains an edge (i,j) iff `edges.contains((i, j))`.
// @tparam T    Node Type.
// @return
// _1 : Number of nodes in the result graph.
// _2 : Edges of the result graph. The graph contains an edge (i,j) iff `result._1(i).contains(j)`.
// _3 : Mapping from nodes to node ids.
// _4 : Mapping from node ids to nodes.
func SCC_ToFastGraph[T any](_ SCC, nodes []T, edges []rt.Tuple2[T, T]) (int, [][]int, func(T) int, func(int) T) {
	var reverse []T
	var indices rt.Map[T, int]
	id := func(x T) int {
		if i, ok := indices.Get(x).Unpack(); ok { return i }
		i := len(reverse)
		indices = indices.Updated(x, i)
		reverse = append(reverse, x)
		return i
	}
	for _, node := range nodes { id(node) }
	var idEdges []rt.Tuple2[int, int]
	for _, edge := range edges { idEdges = append(idEdges, rt.T2(id(edge.F1), id(edge.F2))) }
	n := len(reverse)
	fastIdEdges := make([][]int, n)
	for _, edge := range idEdges { fastIdEdges[edge.F1] = append(fastIdEdges[edge.F1], edge.F2) }
	for i, es := range fastIdEdges {
		slices.Sort(es)
		fastIdEdges[i] = slices.Compact(es)
	}
	rev := func(i int) T {
		if i < 0 || i >= n { panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: %d", i))) }
		return reverse[i]
	}
	return n, fastIdEdges, id, rev
}

// Chopper with support for plugins used by Gobra, in particular Viper's termination plugin.
type PluginAwareChopperT struct{ chopperLikeBase }
var PluginAwareChopper = &PluginAwareChopperT{chopperLikeBase{pluginAware: true}}


func (*chopperLikeBase) Is_ChopperLike() {}
func (*chopperLikeBase) Is_ViperGraphs() {}
func (*chopperLikeBase) Is_Edges() {}
func (*chopperLikeBase) Is_Vertices() {}
func (*chopperLikeBase) Is_Cut() {}
func (*chopperLikeBase) Is_SCC() {}
func (*PluginAwareChopperT) Is_PluginAwareEdges() {}

func (c *chopperLikeBase) Dependencies(m Member) []rt.Tuple2[Vertex, Vertex] {
	if c.pluginAware { return PluginAwareEdges_Dependencies(m) }
	return Edges_Dependencies(m)
}
func (*chopperLikeBase) DependenciesToChildren(n Node, v Vertex) []rt.Tuple2[Vertex, Vertex] { return Edges_DependenciesToChildren(n, v) }
func (*chopperLikeBase) Usages(n Node) []Vertex { return Edges_Usages(n) }
func (*chopperLikeBase) DirectUsages() rt.PF[Node, []Vertex] { return Edges_DirectUsages() }
func (*chopperLikeBase) ToDefVertex(m Member) Vertex { return Vertices_ToDefVertex(m) }
func (*chopperLikeBase) ToUseVertex(m Member) Vertex { return Vertices_ToUseVertex(m) }
func (*chopperLikeBase) Inverse(p *Program) func(rt.Set[Vertex]) *Program { return Vertices_Inverse(p) }
