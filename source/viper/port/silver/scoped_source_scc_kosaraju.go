// JGraphT 1.5.0 KosarajuStrongConnectivityInspector, pinned source,
// EPL-2.0 or LGPL-2.1-or-later. Actual Java collection chronology.
// Requires real source graph callbacks/identity: no native graph substitute.
package silver
type sourceSCCGraphSet[A any]struct{size func()(int32,bool);each func(func(A)bool)bool;iterator func()*sourceGraphUnmodifiableIterator[A]}
type sourceSCCGraph[V,E any]struct{
 requireDirected func()bool
 vertices func()(*sourceSCCGraphSet[V],bool)
 outgoing,incoming func(V)(*sourceSCCGraphSet[E],bool)
 target,source func(E)(V,bool)
}
type sourceSCCJavaPresent struct{value byte}
// Selected static PRESENT owner provided by actual HashSet module.
type sourceSCCJavaSet[V any]struct{m *sourceSCCJavaHashMap[V,*sourceSCCJavaPresent];present *sourceSCCJavaPresent}
func sourceNewSCCJavaSet[V any](law *sourceSCCJavaKeyLaw[V],present *sourceSCCJavaPresent)(*sourceSCCJavaSet[V],bool){
 if present==nil{return nil,false};m,ok:=sourceNewSCCJavaHashMap[V,*sourceSCCJavaPresent](law,nil);if !ok{return nil,false}
 return &sourceSCCJavaSet[V]{m,present},true
}
func(s *sourceSCCJavaSet[V])add(v V)(bool,bool){
 old,_,ok:=s.m.put(v,s.present);return old==nil,ok
}
type sourceSCCVertexData[V any]struct{bitfield byte;vertex V;finishedData *sourceSCCVertexData[V]}
func(d *sourceSCCVertexData[V])discovered()bool{return d.bitfield&1==1}
func(d *sourceSCCVertexData[V])finished()bool{return d.bitfield&2==2}
func(d *sourceSCCVertexData[V])setDiscovered(v bool){if v{d.bitfield|=1}else{d.bitfield &^=1}}
func(d *sourceSCCVertexData[V])setFinished(v bool){if v{d.bitfield|=2}else{d.bitfield &^=2}}
func sourceNewSCCVertex[V any](v V)*sourceSCCVertexData[V]{
 d:=&sourceSCCVertexData[V]{};d.setDiscovered(false);d.setFinished(false);d.vertex=v;return d
}
func sourceNewSCCFinishedVertex[V any](v *sourceSCCVertexData[V])*sourceSCCVertexData[V]{
 d:=&sourceSCCVertexData[V]{};d.setDiscovered(true);d.setFinished(true);d.finishedData=v;return d
}
type sourceSCCKosaraju[V,E any]struct{
 graph *sourceSCCGraph[V,E];law *sourceSCCJavaKeyLaw[V];present *sourceSCCJavaPresent
 orderedVertices *sourceSCCJDKList[*sourceSCCVertexData[V]]
 vertexToVertexData *sourceSCCJavaHashMap[V,*sourceSCCVertexData[V]]
 stronglyConnectedSets *sourceSCCJDKVector[*sourceSCCJavaSet[V]]
 // Technical unavailable owners may not expose the partial Scala result.
 unavailable bool
}
func sourceNewSCCKosaraju[V,E any](g *sourceSCCGraph[V,E],law *sourceSCCJavaKeyLaw[V],p *sourceSCCJavaPresent)(*sourceSCCKosaraju[V,E],bool){
 if g==nil||g.requireDirected==nil||!g.requireDirected()||law==nil||p==nil{return nil,false}
 return &sourceSCCKosaraju[V,E]{graph:g,law:law,present:p},true
}
func(s *sourceSCCKosaraju[V,E])createVertexData()bool{
 if s.graph.vertices==nil{return false}
 vs,ok:=s.graph.vertices();if !ok||vs==nil||vs.size==nil{return false};size,ok:=vs.size();if !ok{return false}
 s.vertexToVertexData,ok=sourceNewSCCJavaHashMap[V,*sourceSCCVertexData[V]](s.law,&size);if !ok{return false}
 vs,ok=s.graph.vertices();if !ok||vs==nil||vs.each==nil{return false}
 return vs.each(func(v V)bool{d:=sourceNewSCCVertex(v);_,_,ok:=s.vertexToVertexData.put(v,d);return ok})
}
type sourceSCCReversedGraph[V,E any]struct{base *sourceSCCGraph[V,E]}
func(s *sourceSCCReversedGraph[V,E])outgoing(v V)(*sourceSCCGraphSet[E],bool){return s.base.incoming(v)}
func(s *sourceSCCReversedGraph[V,E])target(e E)(V,bool){return s.base.source(e)}
func(s *sourceSCCKosaraju[V,E])dfsVisit(outgoing func(V)(*sourceSCCGraphSet[E],bool),target func(E)(V,bool),vertex *sourceSCCVertexData[V],vertices *sourceSCCJavaSet[V])bool{
 if outgoing==nil||target==nil{return false}
 stack:=sourceNewSCCJDKDeque[sourceSCCVertexData[V]]();if !stack.add(vertex){return false}
 for !stack.empty(){
   data,ok:=stack.removeLast();if !ok{return false}
   if !data.discovered(){
      data.setDiscovered(true)
      if vertices!=nil{if _,ok:=vertices.add(data.vertex);!ok{return false}}
      if !stack.add(sourceNewSCCFinishedVertex(data)){return false}
      edges,ok:=outgoing(data.vertex);if !ok||edges==nil||edges.each==nil{return false}
      if !edges.each(func(edge E)bool{
         key,ok:=target(edge);if !ok{return false}
         targetData,found,ok:=s.vertexToVertexData.get(key);if !ok||!found||targetData==nil{return false}
         if !targetData.discovered(){return stack.add(targetData)}
         return true
      }){return false}
   }else if data.finished(){if vertices==nil{s.orderedVertices.addFirst(data.finishedData)}}
 }
 return true
}
func(s *sourceSCCKosaraju[V,E])connectedSets()(*sourceSCCJDKVector[*sourceSCCJavaSet[V]],bool){
 if s==nil||s.unavailable{return nil,false}
 if s.stronglyConnectedSets==nil{
   s.orderedVertices=&sourceSCCJDKList[*sourceSCCVertexData[V]]{}
   s.stronglyConnectedSets=sourceNewSCCJDKVector[*sourceSCCJavaSet[V]]()
   fail:=func()(*sourceSCCJDKVector[*sourceSCCJavaSet[V]],bool){s.unavailable=true;return nil,false}
   if !s.createVertexData(){return fail()}
   if !s.vertexToVertexData.valuesView().each(func(data *sourceSCCVertexData[V])bool{
      if !data.discovered(){return s.dfsVisit(s.graph.outgoing,s.graph.target,data,nil)};return true
   }){return fail()}
   inverse:=&sourceSCCReversedGraph[V,E]{s.graph}
   if s.graph.incoming==nil||s.graph.source==nil{return fail()}
   if !s.vertexToVertexData.valuesView().each(func(d *sourceSCCVertexData[V])bool{d.setDiscovered(false);d.setFinished(false);return true}){return fail()}
   if !s.orderedVertices.each(func(d *sourceSCCVertexData[V])bool{
      if !d.discovered(){
         set,ok:=sourceNewSCCJavaSet(s.law,s.present);if !ok||!s.stronglyConnectedSets.add(set){return false}
         return s.dfsVisit(inverse.outgoing,inverse.target,d,set)
      }
      return true
   }){return fail()}
   s.orderedVertices=nil;s.vertexToVertexData=nil
 }
 return s.stronglyConnectedSets,true
}
