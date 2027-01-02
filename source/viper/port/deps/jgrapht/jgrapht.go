// Stand-in for org.jgrapht as used by Viper. The API is documented in API.md.
//
// Source: deps jgrapht (library stand-in, not a Viper source file)

package jgrapht

// DefaultEdge is an edge of a DefaultDirectedGraph. Edges are compared by identity.
type DefaultEdge[V comparable] struct {
	source V
	target V
}

// DefaultDirectedGraph is a directed graph that allows self-loops and rejects duplicate edges.
type DefaultDirectedGraph[V comparable] struct {
	vertices []V
	out      map[V][]*DefaultEdge[V]
	in       map[V][]*DefaultEdge[V]
	edges    []*DefaultEdge[V]
}

func NewDefaultDirectedGraph[V comparable]() *DefaultDirectedGraph[V] {
	return &DefaultDirectedGraph[V]{
		out: map[V][]*DefaultEdge[V]{},
		in:  map[V][]*DefaultEdge[V]{},
	}
}

func (g *DefaultDirectedGraph[V]) ContainsVertex(v V) bool {
	_, ok := g.out[v]
	return ok
}

func (g *DefaultDirectedGraph[V]) AddVertex(v V) bool {
	if g.ContainsVertex(v) {
		return false
	}
	g.out[v] = nil
	g.in[v] = nil
	g.vertices = append(g.vertices, v)
	return true
}

func (g *DefaultDirectedGraph[V]) AddEdge(s, t V) bool {
	if !g.ContainsVertex(s) || !g.ContainsVertex(t) {
		panic("no such vertex in graph")
	}
	for _, e := range g.out[s] {
		if e.target == t {
			return false
		}
	}
	e := &DefaultEdge[V]{source: s, target: t}
	g.out[s] = append(g.out[s], e)
	g.in[t] = append(g.in[t], e)
	g.edges = append(g.edges, e)
	return true
}

func (g *DefaultDirectedGraph[V]) VertexSet() []V {
	return append([]V(nil), g.vertices...)
}

func (g *DefaultDirectedGraph[V]) EdgeSet() []*DefaultEdge[V] {
	return append([]*DefaultEdge[V](nil), g.edges...)
}

func (g *DefaultDirectedGraph[V]) GetEdgeSource(e *DefaultEdge[V]) V {
	return e.source
}

func (g *DefaultDirectedGraph[V]) GetEdgeTarget(e *DefaultEdge[V]) V {
	return e.target
}

func (g *DefaultDirectedGraph[V]) IncomingEdgesOf(v V) []*DefaultEdge[V] {
	return append([]*DefaultEdge[V](nil), g.in[v]...)
}

func (g *DefaultDirectedGraph[V]) OutgoingEdgesOf(v V) []*DefaultEdge[V] {
	return append([]*DefaultEdge[V](nil), g.out[v]...)
}

func (g *DefaultDirectedGraph[V]) InDegreeOf(v V) int {
	return len(g.in[v])
}

func (g *DefaultDirectedGraph[V]) OutDegreeOf(v V) int {
	return len(g.out[v])
}

func (g *DefaultDirectedGraph[V]) RemoveEdge(e *DefaultEdge[V]) bool {
	found := false
	for _, x := range g.out[e.source] {
		if x == e {
			found = true
			break
		}
	}
	if !found {
		return false
	}
	g.out[e.source] = withoutEdge(g.out[e.source], e)
	g.in[e.target] = withoutEdge(g.in[e.target], e)
	g.edges = withoutEdge(g.edges, e)
	return true
}

func withoutEdge[V comparable](xs []*DefaultEdge[V], e *DefaultEdge[V]) []*DefaultEdge[V] {
	out := make([]*DefaultEdge[V], 0, len(xs))
	for _, x := range xs {
		if x != e {
			out = append(out, x)
		}
	}
	return out
}

// StrongConnectivityInspector computes strongly connected components.
// Gabow and Kosaraju both map to Tarjan's algorithm here; the component sets are the same.
type StrongConnectivityInspector[V comparable] struct {
	g *DefaultDirectedGraph[V]
}

func NewGabowStrongConnectivityInspector[V comparable](g *DefaultDirectedGraph[V]) *StrongConnectivityInspector[V] {
	return &StrongConnectivityInspector[V]{g: g}
}

func NewKosarajuStrongConnectivityInspector[V comparable](g *DefaultDirectedGraph[V]) *StrongConnectivityInspector[V] {
	return &StrongConnectivityInspector[V]{g: g}
}

// StronglyConnectedSets returns the components, sinks first. Members keep insertion order.
func (s *StrongConnectivityInspector[V]) StronglyConnectedSets() [][]V {
	index := map[V]int{}
	low := map[V]int{}
	onStack := map[V]bool{}
	var stack []V
	next := 0
	var result [][]V

	var strong func(v V)
	strong = func(v V) {
		index[v] = next
		low[v] = next
		next++
		stack = append(stack, v)
		onStack[v] = true
		for _, e := range s.g.out[v] {
			w := e.target
			if _, seen := index[w]; !seen {
				strong(w)
				low[v] = min(low[v], low[w])
			} else if onStack[w] {
				low[v] = min(low[v], index[w])
			}
		}
		if low[v] == index[v] {
			var comp []V
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w] = false
				comp = append(comp, w)
				if w == v {
					break
				}
			}
			for i, j := 0, len(comp)-1; i < j; i, j = i+1, j-1 {
				comp[i], comp[j] = comp[j], comp[i]
			}
			result = append(result, comp)
		}
	}

	for _, v := range s.g.vertices {
		if _, seen := index[v]; !seen {
			strong(v)
		}
	}
	return result
}

// CycleDetector finds cycles in a DefaultDirectedGraph.
type CycleDetector[V comparable] struct {
	g *DefaultDirectedGraph[V]
}

func NewCycleDetector[V comparable](g *DefaultDirectedGraph[V]) *CycleDetector[V] {
	return &CycleDetector[V]{g: g}
}

// DetectCycles reports whether the graph has a cycle (a self-loop counts).
func (c *CycleDetector[V]) DetectCycles() bool {
	for _, comp := range NewGabowStrongConnectivityInspector(c.g).StronglyConnectedSets() {
		if len(comp) > 1 {
			return true
		}
	}
	for _, e := range c.g.edges {
		if e.source == e.target {
			return true
		}
	}
	return false
}

// FindCyclesContainingVertex returns the vertices lying on cycles through v, or nil when none exist.
func (c *CycleDetector[V]) FindCyclesContainingVertex(v V) []V {
	if !c.g.ContainsVertex(v) {
		panic("no such vertex in graph")
	}
	for _, comp := range NewGabowStrongConnectivityInspector(c.g).StronglyConnectedSets() {
		for _, w := range comp {
			if w != v {
				continue
			}
			if len(comp) > 1 || c.hasSelfLoop(v) {
				return comp
			}
			return nil
		}
	}
	return nil
}

func (c *CycleDetector[V]) hasSelfLoop(v V) bool {
	for _, e := range c.g.out[v] {
		if e.target == v {
			return true
		}
	}
	return false
}

// TopologicalOrderIterator yields the vertices of an acyclic graph in topological order.
type TopologicalOrderIterator[V comparable] struct {
	order []V
	pos   int
}

// NewTopologicalOrderIterator panics `Graph is not a DAG` when the graph has a cycle.
func NewTopologicalOrderIterator[V comparable](g *DefaultDirectedGraph[V]) *TopologicalOrderIterator[V] {
	indegree := map[V]int{}
	var queue []V
	for _, v := range g.vertices {
		indegree[v] = len(g.in[v])
		if indegree[v] == 0 {
			queue = append(queue, v)
		}
	}
	var order []V
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		order = append(order, v)
		for _, e := range g.out[v] {
			indegree[e.target]--
			if indegree[e.target] == 0 {
				queue = append(queue, e.target)
			}
		}
	}
	if len(order) != len(g.vertices) {
		panic("Graph is not a DAG")
	}
	return &TopologicalOrderIterator[V]{order: order}
}

func (it *TopologicalOrderIterator[V]) HasNext() bool {
	return it.pos < len(it.order)
}

func (it *TopologicalOrderIterator[V]) Next() V {
	if !it.HasNext() {
		panic("no such element")
	}
	v := it.order[it.pos]
	it.pos++
	return v
}
