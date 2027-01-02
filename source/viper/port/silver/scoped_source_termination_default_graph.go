// JGraphT1.5.0 AbstractBaseGraph, DefaultDirectedGraph and
// FastLookupDirectedSpecifics selected source graph, EPL-2.0 OR LGPL-2.1-or-later.
// Actual JVM DefaultEdge class/supplier/identityHash witnesses required.
package silver
type sourceFunctionDefaultEdge struct{
 self *sourceFunctionDefaultEdge; witness *sourceFunctionGraphRuntimeWitness
 source,target *Function
}
type sourceFunctionGraphRuntimeWitness struct{
 // Actual SupplierUtil.createSupplier(classOf[DefaultEdge]) demand;
 // no class/reflection emulation or pointer-derived Object.hashCode.
 createSupplier func() (func()(*sourceFunctionDefaultEdge,bool),bool)
 identityHash func(*sourceFunctionDefaultEdge)(uint32,bool)
 present *sourceSCCJavaPresent
}
func(w *sourceFunctionGraphRuntimeWitness)edgeKnown(e *sourceFunctionDefaultEdge)bool{return e!=nil&&e.self==e&&e.witness==w}
type sourceFunctionGraphType struct{directed,undirected,selfLoops,multipleEdges,weighted,allowsCycles,modifiable bool}
func sourceNewFunctionGraphType()*sourceFunctionGraphType{
 // Actual new Builder defaults before directed(),allowMultipleEdges(false),
 // allowSelfLoops(true),weighted(false), then fresh immutable graph type.
 builder:=&sourceFunctionGraphType{false,true,true,true,false,true,true}
 builder.directed=true;builder.undirected=false
 builder.multipleEdges=false;builder.selfLoops=true;builder.weighted=false
 t:=*builder;return &t
}
type sourceFunctionGraphEdgeSetFactory struct{}
func(*sourceFunctionGraphEdgeSetFactory)create(*Function)*sourceGraphUnenforcedSet[any]{return sourceNewGraphUnenforcedSet[any]()}
type sourceFunctionGraphContainer struct{
 incoming,outgoing *sourceGraphUnenforcedSet[any]
 incomingView,outgoingView *sourceSCCGraphSet[any]
}
func sourceNewFunctionGraphContainer(f *sourceFunctionGraphEdgeSetFactory,v *Function)*sourceFunctionGraphContainer{
 i:=f.create(v);o:=f.create(v);return &sourceFunctionGraphContainer{incoming:i,outgoing:o}
}
type sourceFunctionDefaultGraph struct{
 self *sourceFunctionDefaultGraph
 t *sourceFunctionGraphType
 law *sourceSCCJavaKeyLaw[*Function]; witness *sourceFunctionGraphRuntimeWitness
 supplier func()(*sourceFunctionDefaultEdge,bool)
 vertexMap *sourceSCCJavaHashMap[*Function,*sourceFunctionGraphContainer]
 index *sourceSCCJavaHashMap[*sourceGraphPair[*Function],*sourceGraphUnenforcedSet[any]]
 intrusive *sourceSCCJavaHashMap[*sourceFunctionDefaultEdge,*sourceFunctionDefaultEdge]
 factory *sourceFunctionGraphEdgeSetFactory
 unmodifiableVertices *sourceSCCGraphSet[*Function]
}
func sourceNewFunctionDefaultGraph(law *sourceSCCJavaKeyLaw[*Function],w *sourceFunctionGraphRuntimeWitness)(*sourceFunctionCallGraphOwner,bool){
 if w==nil||w.createSupplier==nil||w.identityHash==nil||law==nil{return nil,false}
 supplier,k:=w.createSupplier();if !k||supplier==nil{return nil,false}
 t:=sourceNewFunctionGraphType()
 // Actual source graph specificity factory then directed maps and edge
 // set factory; independent intrusive specifics factory afterward.
 g:=&sourceFunctionDefaultGraph{t:t,law:law,witness:w,supplier:supplier}
 g.self=g
 if t.directed&&t.undirected{return nil,false}
 if !(t.directed&&!t.undirected){return nil,false}
 g.vertexMap,k=sourceNewSCCJavaLinkedHashMap[*Function,*sourceFunctionGraphContainer](law);if !k{return nil,false}
 g.index,k=sourceNewSCCJavaHashMap[*sourceGraphPair[*Function],*sourceGraphUnenforcedSet[any]](sourceGraphPairLaw(law),nil);if !k{return nil,false}
 g.factory=&sourceFunctionGraphEdgeSetFactory{}
 if t.weighted{return nil,false}
 edgeLaw:=&sourceSCCJavaKeyLaw[*sourceFunctionDefaultEdge]{
    hash:func(e *sourceFunctionDefaultEdge)(uint32,bool){if !w.edgeKnown(e){return 0,false};return w.identityHash(e)},
    same:func(a,b *sourceFunctionDefaultEdge)(bool,bool){return a==b,w.edgeKnown(a)&&w.edgeKnown(b)},
    equal:func(a,b *sourceFunctionDefaultEdge)(bool,bool){return a==b,w.edgeKnown(a)&&w.edgeKnown(b)},
 }
 g.intrusive,k=sourceNewSCCJavaLinkedHashMap[*sourceFunctionDefaultEdge,*sourceFunctionDefaultEdge](edgeLaw);if !k{return nil,false}
 graph:=&sourceSCCGraph[*Function,any]{
    requireDirected:func()bool{return g.self==g&&g.t.directed&&!g.t.undirected},
    vertices:g.vertices,outgoing:func(v *Function)(*sourceSCCGraphSet[any],bool){return g.edgesOf(v,false)},
    incoming:func(v *Function)(*sourceSCCGraphSet[any],bool){return g.edgesOf(v,true)},
    target:func(e any)(*Function,bool){return g.endpoint(e,false)},source:func(e any)(*Function,bool){return g.endpoint(e,true)},
 }
 return &sourceFunctionCallGraphOwner{graph:graph,law:law,addVertex:g.addVertex,addEdge:g.addEdge},true
}
func(g *sourceFunctionDefaultGraph)containsVertex(v *Function)(bool,bool){
 if g.self!=g||!sourceFunctionGraphKeyKnown(v){return false,false}
 keys:=g.vertexMap.keysView();return keys.owner.containsKey(v)
}
func(g *sourceFunctionDefaultGraph)vertices()(*sourceSCCGraphSet[*Function],bool){
 if g.self!=g{return nil,false}
 if g.unmodifiableVertices==nil{
    keys:=g.vertexMap.keysView()
    g.unmodifiableVertices=sourceGraphUnmodifiableSet(func()(int32,bool){return keys.owner.size,true},keys.linkedIterator)
 }
 return g.unmodifiableVertices,true
}
func(g *sourceFunctionDefaultGraph)addVertex(v *Function)bool{
 if v==nil{return false}
 present,k:=g.containsVertex(v);if !k||present{return k}
 // DirectedSpecifics.addVertex uses independent map.get after contains.
 c,_,k:=g.vertexMap.get(v);if !k{return false}
 if c==nil{_,_,k=g.vertexMap.put(v,sourceNewFunctionGraphContainer(g.factory,v))}
 return k
}
func(g *sourceFunctionDefaultGraph)container(v *Function)(*sourceFunctionGraphContainer,bool){
 c,_,k:=g.vertexMap.get(v);if !k{return nil,false}
 if c==nil{c=sourceNewFunctionGraphContainer(g.factory,v);_,_,k=g.vertexMap.put(v,c)}
 return c,k
}
func(g *sourceFunctionDefaultGraph)edgesOf(v *Function,incoming bool)(*sourceSCCGraphSet[any],bool){
 exists,k:=g.containsVertex(v);if !k||!exists{return nil,false}
 c,k:=g.container(v);if !k{return nil,false}
 if incoming{
    if c.incomingView==nil{c.incomingView=c.incoming.unmodifiable()};return c.incomingView,true
 }
 if c.outgoingView==nil{c.outgoingView=c.outgoing.unmodifiable()};return c.outgoingView,true
}
func(g *sourceFunctionDefaultGraph)endpoint(a any,source bool)(*Function,bool){
 e,k:=a.(*sourceFunctionDefaultEdge);if !k||!g.witness.edgeKnown(e){return nil,false}
 // UniformIntrusiveEdgesSpecifics.getIntrusiveEdge sees actual
 // DefaultEdge instanceof IntrusiveEdge, so does not do map.get.
 if source{return e.source,e.source!=nil};return e.target,e.target!=nil
}
func(g *sourceFunctionDefaultGraph)addEdge(from,to *Function)bool{
 // AbstractBaseGraph.assertVertexExist in source, target order.
 exists,k:=g.containsVertex(from);if !k||!exists{return false}
 exists,k=g.containsVertex(to);if !k||!exists{return false}
 // Selected graph permits self loops; no source.equals demand here.
 if !g.t.selfLoops||g.supplier==nil||g.t.multipleEdges{return false}
 // FastLookupDirectedSpecifics.getEdge allocates fresh Pair.
 es,_,k:=g.index.get(&sourceGraphPair[*Function]{from,to});if !k{return false}
 if es!=nil&&es.size!=0{
    _,found,k:=es.first();return k&&found // actual duplicate edge return ignored
 }
 e,k:=g.supplier();if !k||!g.witness.edgeKnown(e)||e.source!=nil||e.target!=nil{return false}
 c,k:=g.container(from);if !k||!c.outgoing.add(e){return false}
 c,k=g.container(to);if !k||!c.incoming.add(e){return false}
 // Separate fresh Pair for addToIndex and independent get.
 pair:=&sourceGraphPair[*Function]{from,to}
 es,_,k=g.index.get(pair);if !k{return false}
 if es!=nil{if !es.add(e){return false}}else{
    es=g.factory.create(from);if !es.add(e){return false}
    if _,_,k=g.index.put(pair,es);!k{return false}
 }
 // Actual UniformIntrusiveEdgesSpecifics.add after touching vertices.
 exists,k=g.intrusive.containsKey(e);if !k||exists{return false}
 e.source=from;e.target=to
 _,_,k=g.intrusive.put(e,e);return k
}
func sourceFunctionDefaultGraphFactory(w *sourceFunctionGraphRuntimeWitness)(*sourceFunctionGraphFactory,bool){
 if w==nil||w.present==nil||w.createSupplier==nil||w.identityHash==nil{return nil,false}
 return &sourceFunctionGraphFactory{
   construct:func(law *sourceSCCJavaKeyLaw[*Function])(*sourceFunctionCallGraphOwner,bool){return sourceNewFunctionDefaultGraph(law,w)},
   present:w.present,
 },true
}
