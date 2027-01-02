// JGraphT1.5.0 DefaultDirectedGraph and AbstractBaseGraph,
// EPL-2.0 OR LGPL-2.1-or-later. Selected generic source vertex owners
// for function-height graphs; actual DefaultEdge witness mandatory.
package silver

type sourceHeightDefaultEdge[V any]struct{
    self *sourceHeightDefaultEdge[V];witness *sourceHeightGraphWitness[V]
    source,target V;sourceSet,targetSet bool
}
type sourceHeightGraphWitness[V any]struct{
    knownVertex func(V)bool
    createSupplier func()(func()(*sourceHeightDefaultEdge[V],bool),bool)
    identityHash func(*sourceHeightDefaultEdge[V])(uint32,bool)
}
func(w *sourceHeightGraphWitness[V])edgeKnown(e *sourceHeightDefaultEdge[V])bool{return w!=nil&&e!=nil&&e.self==e&&e.witness==w}
type sourceHeightGraphEdgeSetFactory[V any]struct{}
func(*sourceHeightGraphEdgeSetFactory[V])create(V)*sourceGraphUnenforcedSet[any]{return sourceNewGraphUnenforcedSet[any]()}
type sourceHeightGraphContainer struct{incoming,outgoing *sourceGraphUnenforcedSet[any];incomingView,outgoingView *sourceSCCGraphSet[any]}
func sourceNewHeightGraphContainer[V any](f *sourceHeightGraphEdgeSetFactory[V],v V)*sourceHeightGraphContainer{
    i:=f.create(v);o:=f.create(v);return &sourceHeightGraphContainer{incoming:i,outgoing:o}
}
type sourceHeightGraph[V any]struct{
    self *sourceHeightGraph[V]
    t *sourceFunctionGraphType
    law *sourceSCCJavaKeyLaw[V];witness *sourceHeightGraphWitness[V]
    supplier func()(*sourceHeightDefaultEdge[V],bool)
    vertexMap *sourceSCCJavaHashMap[V,*sourceHeightGraphContainer]
    index *sourceSCCJavaHashMap[*sourceGraphPair[V],*sourceGraphUnenforcedSet[any]]
    intrusive *sourceSCCJavaHashMap[*sourceHeightDefaultEdge[V],*sourceHeightDefaultEdge[V]]
    factory *sourceHeightGraphEdgeSetFactory[V]
    unmodifiableVertices *sourceSCCGraphSet[V]
    unmodifiableEdges *sourceSCCGraphSet[*sourceHeightDefaultEdge[V]]
    graph *sourceSCCGraph[V,any]
}
func sourceNewHeightGraph[V any](law *sourceSCCJavaKeyLaw[V],w *sourceHeightGraphWitness[V])(*sourceHeightGraph[V],bool){
    if w==nil||w.knownVertex==nil||w.createSupplier==nil||w.identityHash==nil||law==nil{return nil,false}
    supplier,k:=w.createSupplier();if !k||supplier==nil{return nil,false}
    t:=sourceNewFunctionGraphType()
    // Actual specificity factory before independent intrusive factory,
    // exact reviewed directed source constructor.
    g:=&sourceHeightGraph[V]{t:t,law:law,witness:w,supplier:supplier};g.self=g
    if t.directed&&t.undirected{return nil,false}
    if !(t.directed&&!t.undirected){return nil,false}
    g.vertexMap,k=sourceNewSCCJavaLinkedHashMap[V,*sourceHeightGraphContainer](law);if !k{return nil,false}
    g.index,k=sourceNewSCCJavaHashMap[*sourceGraphPair[V],*sourceGraphUnenforcedSet[any]](sourceGraphPairLaw(law),nil);if !k{return nil,false}
    g.factory=&sourceHeightGraphEdgeSetFactory[V]{}
    if t.weighted{return nil,false}
    edgeLaw:=&sourceSCCJavaKeyLaw[*sourceHeightDefaultEdge[V]]{
        hash:func(e *sourceHeightDefaultEdge[V])(uint32,bool){if !w.edgeKnown(e){return 0,false};return w.identityHash(e)},
        same:func(a,b *sourceHeightDefaultEdge[V])(bool,bool){return a==b,w.edgeKnown(a)&&w.edgeKnown(b)},
        equal:func(a,b *sourceHeightDefaultEdge[V])(bool,bool){return a==b,w.edgeKnown(a)&&w.edgeKnown(b)},
    }
    g.intrusive,k=sourceNewSCCJavaLinkedHashMap[*sourceHeightDefaultEdge[V],*sourceHeightDefaultEdge[V]](edgeLaw);if !k{return nil,false}
    g.graph=&sourceSCCGraph[V,any]{requireDirected:func()bool{return g.self==g&&g.t.directed&&!g.t.undirected},vertices:g.vertices,
        outgoing:func(v V)(*sourceSCCGraphSet[any],bool){return g.edgesOf(v,false)},
        incoming:func(v V)(*sourceSCCGraphSet[any],bool){return g.edgesOf(v,true)},
        target:func(e any)(V,bool){return g.endpoint(e,false)},source:func(e any)(V,bool){return g.endpoint(e,true)}}
    return g,true
}
func(g *sourceHeightGraph[V])containsVertex(v V)(bool,bool){
    if g.self!=g||!g.witness.knownVertex(v){return false,false};keys:=g.vertexMap.keysView();return keys.owner.containsKey(v)
}
func(g *sourceHeightGraph[V])vertices()(*sourceSCCGraphSet[V],bool){
    if g.self!=g{return nil,false}
    if g.unmodifiableVertices==nil{keys:=g.vertexMap.keysView();g.unmodifiableVertices=sourceGraphUnmodifiableSet(func()(int32,bool){return keys.owner.size,true},keys.linkedIterator)}
    return g.unmodifiableVertices,true
}
func(g *sourceHeightGraph[V])edges()(*sourceSCCGraphSet[*sourceHeightDefaultEdge[V]],bool){
    if g.self!=g{return nil,false}
    // Original intrusive edgeMap keySet cached unmodifiable view.
    if g.unmodifiableEdges==nil{keys:=g.intrusive.keysView();g.unmodifiableEdges=sourceGraphUnmodifiableSet(func()(int32,bool){return keys.owner.size,true},keys.linkedIterator)}
    return g.unmodifiableEdges,true
}
func(g *sourceHeightGraph[V])addVertex(v V)bool{
    if !g.witness.knownVertex(v){return false}
    exists,k:=g.containsVertex(v);if !k||exists{return k}
    c,_,k:=g.vertexMap.get(v);if !k{return false}
    if c==nil{_,_,k=g.vertexMap.put(v,sourceNewHeightGraphContainer(g.factory,v))}
    return k
}
func(g *sourceHeightGraph[V])container(v V)(*sourceHeightGraphContainer,bool){
    c,_,k:=g.vertexMap.get(v);if !k{return nil,false}
    if c==nil{c=sourceNewHeightGraphContainer(g.factory,v);_,_,k=g.vertexMap.put(v,c)}
    return c,k
}
func(g *sourceHeightGraph[V])edgesOf(v V,incoming bool)(*sourceSCCGraphSet[any],bool){
    exists,k:=g.containsVertex(v);if !k||!exists{return nil,false}
    c,k:=g.container(v);if !k{return nil,false}
    if incoming{if c.incomingView==nil{c.incomingView=c.incoming.unmodifiable()};return c.incomingView,true}
    if c.outgoingView==nil{c.outgoingView=c.outgoing.unmodifiable()};return c.outgoingView,true
}
func(g *sourceHeightGraph[V])inDegreeOf(v V)(int32,bool){
    exists,k:=g.containsVertex(v);if !k||!exists{return 0,false}
    c,k:=g.container(v);if !k{return 0,false}
    return c.incoming.size,true
}
func(g *sourceHeightGraph[V])endpoint(a any,source bool)(V,bool){
    var zero V
    e,k:=a.(*sourceHeightDefaultEdge[V]);if !k||!g.witness.edgeKnown(e){return zero,false}
    // Actual DefaultEdge IntrusiveEdge field access, no map.get.
    if source{return e.source,e.sourceSet&&g.witness.knownVertex(e.source)}
    return e.target,e.targetSet&&g.witness.knownVertex(e.target)
}
func(g *sourceHeightGraph[V])addEdge(from,to V)bool{
    exists,k:=g.containsVertex(from);if !k||!exists{return false}
    exists,k=g.containsVertex(to);if !k||!exists{return false}
    if !g.t.selfLoops||g.supplier==nil||g.t.multipleEdges{return false}
    // Actual duplicate lookup then independent supplier and containers.
    es,_,k:=g.index.get(&sourceGraphPair[V]{from,to});if !k{return false}
    if es!=nil&&es.size!=0{_,found,k:=es.first();return k&&found}
    e,k:=g.supplier();if !k||!g.witness.edgeKnown(e)||e.sourceSet||e.targetSet{return false}
    c,k:=g.container(from);if !k||!c.outgoing.add(e){return false}
    c,k=g.container(to);if !k||!c.incoming.add(e){return false}
    pair:=&sourceGraphPair[V]{from,to};es,_,k=g.index.get(pair);if !k{return false}
    if es!=nil{if !es.add(e){return false}}else{es=g.factory.create(from);if !es.add(e){return false};if _,_,k=g.index.put(pair,es);!k{return false}}
    exists,k=g.intrusive.containsKey(e);if !k||exists{return false}
    e.source=from;e.sourceSet=true;e.target=to;e.targetSet=true;_,_,k=g.intrusive.put(e,e);return k
}
