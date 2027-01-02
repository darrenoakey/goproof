# deps/jgrapht — stand-in for org.jgrapht (graph, connectivity, cycle, traverse)

Go package `jgrapht` at import path `gobra-direct/viper/deps/jgrapht`.

## Used by Viper (silicon/silver)

* `org.jgrapht.graph.{DefaultDirectedGraph, DefaultEdge}`
* `org.jgrapht.alg.connectivity.{GabowStrongConnectivityInspector, KosarajuStrongConnectivityInspector}`
* `org.jgrapht.alg.cycle.CycleDetector`
* `org.jgrapht.traverse.TopologicalOrderIterator`

## Mapping

| Scala / Java | Go |
|---|---|
| `new DefaultDirectedGraph[V, DefaultEdge](classOf[DefaultEdge])` | `jgrapht.NewDefaultDirectedGraph[V]()` returns `*DefaultDirectedGraph[V]` |
| type `DefaultDirectedGraph[V, DefaultEdge]` | `*jgrapht.DefaultDirectedGraph[V]` |
| `DefaultEdge` (edge type) | `*jgrapht.DefaultEdge[V]` (a pointer; each edge has identity) |
| `g.addVertex(v)` | `g.AddVertex(v) bool` (false if already present) |
| `g.addEdge(s, t)` | `g.AddEdge(s, t) bool` (false if the edge already exists; panics `no such vertex in graph` if an endpoint is missing) |
| `g.vertexSet()` | `g.VertexSet() []V` (copy, insertion order) |
| `g.edgeSet()` | `g.EdgeSet() []*DefaultEdge[V]` (copy, insertion order) |
| `g.getEdgeSource(e)` / `getEdgeTarget(e)` | `g.GetEdgeSource(e)` / `g.GetEdgeTarget(e)` |
| `g.incomingEdgesOf(v)` / `outgoingEdgesOf(v)` | `g.IncomingEdgesOf(v)` / `g.OutgoingEdgesOf(v)` (copies) |
| `g.outDegreeOf(v)` / `inDegreeOf(v)` | `g.OutDegreeOf(v) int` / `g.InDegreeOf(v) int` |
| `g.removeEdge(e)` | `g.RemoveEdge(e) bool` |
| `g.containsVertex(v)` | `g.ContainsVertex(v) bool` |
| `new GabowStrongConnectivityInspector(g).stronglyConnectedSets()` | `jgrapht.NewGabowStrongConnectivityInspector(g).StronglyConnectedSets() [][]V` |
| `new KosarajuStrongConnectivityInspector(g).stronglyConnectedSets()` | `jgrapht.NewKosarajuStrongConnectivityInspector(g).StronglyConnectedSets() [][]V` |
| `new CycleDetector(g).detectCycles()` | `jgrapht.NewCycleDetector(g).DetectCycles() bool` |
| `new CycleDetector(g).findCyclesContainingVertex(v)` | `jgrapht.NewCycleDetector(g).FindCyclesContainingVertex(v) []V` |
| `new TopologicalOrderIterator(g)` (`hasNext`/`next`) | `jgrapht.NewTopologicalOrderIterator(g)` with `HasNext() bool` and `Next() V` |

Vertices must be comparable Go values. A Scala vertex that is a mutable set (for example a strongly connected component `MSet[FuncName]`) must be translated to an index or key before it becomes a vertex.

## Stand-in behaviour (deliberate, documented)

* Strongly connected components are computed by Tarjan's algorithm for both inspectors. Both return the same sets of vertices. Components come out in reverse topological order (sinks first), and the vertices inside one component keep their insertion order. Java's HashSet order is unspecified, so callers must not depend on the order of the component list.
* `FindCyclesContainingVertex(v)` returns the strongly connected component of `v` when that component is non-trivial (more than one vertex, or `v` has a self-loop). Otherwise it returns nil. Every vertex of a non-trivial component lies on a cycle through `v`.
* `DetectCycles` is true iff some component has more than one vertex, or there is a self-loop.
* `TopologicalOrderIterator` is Kahn's algorithm with a FIFO queue, seeded in vertex insertion order. The constructor panics `Graph is not a DAG` when a cycle exists, as the Java iterator does.
* `IncomingEdgesOf` and `OutgoingEdgesOf` return copies, so removing edges while iterating over them is safe. Whether Java's view allows this is an assumption I have not verified.
* `DefaultDirectedGraph` allows self-loops and rejects duplicate edges between the same ordered pair, as jgrapht's default directed graph does.
