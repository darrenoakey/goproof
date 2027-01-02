// JGraphT1.5.0 AbstractBaseGraph, DefaultDirectedGraph and
// FastLookupDirectedSpecifics selected source graph, EPL-2.0 OR LGPL-2.1-or-later.
// Actual JVM DefaultEdge class/supplier/identityHash witnesses required.
package silver
type sourceMethodDefaultEdge struct{
 self *sourceMethodDefaultEdge; witness *sourceMethodGraphRuntimeWitness
 source,target *Method
}
type sourceMethodGraphRuntimeWitness struct{
 // Actual SupplierUtil.createSupplier(classOf[DefaultEdge]) demand;
 // no class/reflection emulation or pointer-derived Object.hashCode.
 createSupplier func() (func()(*sourceMethodDefaultEdge,bool),bool)
 identityHash func(*sourceMethodDefaultEdge)(uint32,bool)
 present *sourceSCCJavaPresent
}
func(w *sourceMethodGraphRuntimeWitness)edgeKnown(e *sourceMethodDefaultEdge)bool{return e!=nil&&e.self==e&&e.witness==w}
type sourceMethodGraphEdgeSetFactory struct{}
func(*sourceMethodGraphEdgeSetFactory)create(*Method)*sourceGraphUnenforcedSet[any]{return sourceNewGraphUnenforcedSet[any]()}
type sourceMethodGraphContainer struct{
 incoming,outgoing *sourceGraphUnenforcedSet[any]
 incomingView,outgoingView *sourceSCCGraphSet[any]
}
func sourceNewMethodGraphContainer(f *sourceMethodGraphEdgeSetFactory,v *Method)*sourceMethodGraphContainer{
 i:=f.create(v);o:=f.create(v);return &sourceMethodGraphContainer{incoming:i,outgoing:o}
}
type sourceMethodDefaultGraph struct{
 self *sourceMethodDefaultGraph
 t *sourceFunctionGraphType
 law *sourceSCCJavaKeyLaw[*Method]; witness *sourceMethodGraphRuntimeWitness
 supplier func()(*sourceMethodDefaultEdge,bool)
 vertexMap *sourceSCCJavaHashMap[*Method,*sourceMethodGraphContainer]
 index *sourceSCCJavaHashMap[*sourceGraphPair[*Method],*sourceGraphUnenforcedSet[any]]
 intrusive *sourceSCCJavaHashMap[*sourceMethodDefaultEdge,*sourceMethodDefaultEdge]
 factory *sourceMethodGraphEdgeSetFactory
 unmodifiableVertices *sourceSCCGraphSet[*Method]
}
func sourceNewMethodDefaultGraph(law *sourceSCCJavaKeyLaw[*Method],w *sourceMethodGraphRuntimeWitness)(*sourceMethodCallGraphOwner,bool){
 if w==nil||w.createSupplier==nil||w.identityHash==nil||law==nil{return nil,false}
 supplier,k:=w.createSupplier();if !k||supplier==nil{return nil,false}
 t:=sourceNewFunctionGraphType()
 // Actual source graph specificity factory then directed maps and edge
 // set factory; independent intrusive specifics factory afterward.
 g:=&sourceMethodDefaultGraph{t:t,law:law,witness:w,supplier:supplier}
 g.self=g
 if t.directed&&t.undirected{return nil,false}
 if !(t.directed&&!t.undirected){return nil,false}
 g.vertexMap,k=sourceNewSCCJavaLinkedHashMap[*Method,*sourceMethodGraphContainer](law);if !k{return nil,false}
 g.index,k=sourceNewSCCJavaHashMap[*sourceGraphPair[*Method],*sourceGraphUnenforcedSet[any]](sourceGraphPairLaw(law),nil);if !k{return nil,false}
 g.factory=&sourceMethodGraphEdgeSetFactory{}
 if t.weighted{return nil,false}
 edgeLaw:=&sourceSCCJavaKeyLaw[*sourceMethodDefaultEdge]{
    hash:func(e *sourceMethodDefaultEdge)(uint32,bool){if !w.edgeKnown(e){return 0,false};return w.identityHash(e)},
    same:func(a,b *sourceMethodDefaultEdge)(bool,bool){return a==b,w.edgeKnown(a)&&w.edgeKnown(b)},
    equal:func(a,b *sourceMethodDefaultEdge)(bool,bool){return a==b,w.edgeKnown(a)&&w.edgeKnown(b)},
 }
 g.intrusive,k=sourceNewSCCJavaLinkedHashMap[*sourceMethodDefaultEdge,*sourceMethodDefaultEdge](edgeLaw);if !k{return nil,false}
 graph:=&sourceSCCGraph[*Method,any]{
    requireDirected:func()bool{return g.self==g&&g.t.directed&&!g.t.undirected},
    vertices:g.vertices,outgoing:func(v *Method)(*sourceSCCGraphSet[any],bool){return g.edgesOf(v,false)},
    incoming:func(v *Method)(*sourceSCCGraphSet[any],bool){return g.edgesOf(v,true)},
    target:func(e any)(*Method,bool){return g.endpoint(e,false)},source:func(e any)(*Method,bool){return g.endpoint(e,true)},
 }
 return &sourceMethodCallGraphOwner{graph:graph,law:law,addVertex:g.addVertex,addEdge:g.addEdge},true
}
func(g *sourceMethodDefaultGraph)containsVertex(v *Method)(bool,bool){
 if g.self!=g||!sourceMethodGraphKeyKnown(v){return false,false}
 keys:=g.vertexMap.keysView();return keys.owner.containsKey(v)
}
func(g *sourceMethodDefaultGraph)vertices()(*sourceSCCGraphSet[*Method],bool){
 if g.self!=g{return nil,false}
 if g.unmodifiableVertices==nil{
    keys:=g.vertexMap.keysView()
    g.unmodifiableVertices=sourceGraphUnmodifiableSet(func()(int32,bool){return keys.owner.size,true},keys.linkedIterator)
 }
 return g.unmodifiableVertices,true
}
func(g *sourceMethodDefaultGraph)addVertex(v *Method)bool{
 if v==nil{return false}
 present,k:=g.containsVertex(v);if !k||present{return k}
 // DirectedSpecifics.addVertex uses independent map.get after contains.
 c,_,k:=g.vertexMap.get(v);if !k{return false}
 if c==nil{_,_,k=g.vertexMap.put(v,sourceNewMethodGraphContainer(g.factory,v))}
 return k
}
func(g *sourceMethodDefaultGraph)container(v *Method)(*sourceMethodGraphContainer,bool){
 c,_,k:=g.vertexMap.get(v);if !k{return nil,false}
 if c==nil{c=sourceNewMethodGraphContainer(g.factory,v);_,_,k=g.vertexMap.put(v,c)}
 return c,k
}
func(g *sourceMethodDefaultGraph)edgesOf(v *Method,incoming bool)(*sourceSCCGraphSet[any],bool){
 exists,k:=g.containsVertex(v);if !k||!exists{return nil,false}
 c,k:=g.container(v);if !k{return nil,false}
 if incoming{
    if c.incomingView==nil{c.incomingView=c.incoming.unmodifiable()};return c.incomingView,true
 }
 if c.outgoingView==nil{c.outgoingView=c.outgoing.unmodifiable()};return c.outgoingView,true
}
func(g *sourceMethodDefaultGraph)endpoint(a any,source bool)(*Method,bool){
 e,k:=a.(*sourceMethodDefaultEdge);if !k||!g.witness.edgeKnown(e){return nil,false}
 // UniformIntrusiveEdgesSpecifics.getIntrusiveEdge sees actual
 // DefaultEdge instanceof IntrusiveEdge, so does not do map.get.
 if source{return e.source,e.source!=nil};return e.target,e.target!=nil
}
func(g *sourceMethodDefaultGraph)addEdge(from,to *Method)bool{
 // AbstractBaseGraph.assertVertexExist in source, target order.
 exists,k:=g.containsVertex(from);if !k||!exists{return false}
 exists,k=g.containsVertex(to);if !k||!exists{return false}
 // Selected graph permits self loops; no source.equals demand here.
 if !g.t.selfLoops||g.supplier==nil||g.t.multipleEdges{return false}
 // FastLookupDirectedSpecifics.getEdge allocates fresh Pair.
 es,_,k:=g.index.get(&sourceGraphPair[*Method]{from,to});if !k{return false}
 if es!=nil&&es.size!=0{
    _,found,k:=es.first();return k&&found // actual duplicate edge return ignored
 }
 e,k:=g.supplier();if !k||!g.witness.edgeKnown(e)||e.source!=nil||e.target!=nil{return false}
 c,k:=g.container(from);if !k||!c.outgoing.add(e){return false}
 c,k=g.container(to);if !k||!c.incoming.add(e){return false}
 // Separate fresh Pair for addToIndex and independent get.
 pair:=&sourceGraphPair[*Method]{from,to}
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
func sourceMethodDefaultGraphFactory(w *sourceMethodGraphRuntimeWitness)(*sourceMethodGraphFactory,bool){
 if w==nil||w.present==nil||w.createSupplier==nil||w.identityHash==nil{return nil,false}
 return &sourceMethodGraphFactory{
   construct:func(law *sourceSCCJavaKeyLaw[*Method])(*sourceMethodCallGraphOwner,bool){return sourceNewMethodDefaultGraph(law,w)},
   present:w.present,
 },true
}
