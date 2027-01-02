// Scala 2.13.18 JavaCollectionWrappers/AsScalaConverters,
// Apache-2.0, and JDK21+35 HashMap keySet (GPL-2.0-only with Classpath Exception).
// Silver CallGraph.mutuallyRecursiveVertices actual selected adapter path.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type sourceSCCJavaKeys[K,V any]struct{owner *sourceSCCJavaHashMap[K,V]}
func(m *sourceSCCJavaHashMap[K,V])keysView()*sourceSCCJavaKeys[K,V]{
 if m.keys==nil{m.keys=&sourceSCCJavaKeys[K,V]{m}};return m.keys
}
func(k *sourceSCCJavaKeys[K,V])each(f func(K)bool)bool{
 if k==nil||k.owner==nil||f==nil{return false};return k.owner.eachEntry(func(key K,_ V)bool{return f(key)})
}
type sourceSCCScalaJSetWrapper[V any]struct{underlying *sourceSCCJavaSet[V]}
func(w *sourceSCCScalaJSetWrapper[V])toSet(ops *scalachamp.Ops[V])(scalachamp.Set[V],bool){
 if w==nil||w.underlying==nil||w.underlying.m==nil||ops==nil{return scalachamp.Set[V]{},false}
 // JSetWrapper.knownSize: underlying.isEmpty => 0, else -1.
 if w.underlying.m.size==0{return scalachamp.Empty(ops,scalachamp.SetFactory)}
 b,ok:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !ok{return scalachamp.Set[V]{},false}
 // HashSet.iterator uses the cached Map.keySet, independently new
 // HashIterator; JIteratorWrapper delegates to that iterator.
 if !w.underlying.m.keysView().each(b.Add){return scalachamp.Set[V]{},false}
 return b.Result(),true
}
type sourceSCCScalaJListWrapper[V any]struct{underlying *sourceSCCJDKVector[*sourceSCCJavaSet[V]]}
func(w *sourceSCCScalaJListWrapper[V])mapToSet(ops *scalachamp.Ops[V])(*sourceResolverBuffer[scalachamp.Set[V]],bool){
 if w==nil||w.underlying==nil||ops==nil{return nil,false}
 // JListWrapper.StrictOptimizedSeqOps, ArrayBuffer.newBuilder
 // before iterator. Source wrapper and callback retain actual Java owner.
 b:=sourceResolverEmptyBuffer[scalachamp.Set[V]]()
 if !w.underlying.each(func(s *sourceSCCJavaSet[V])bool{
   if s==nil{return false};sw:=&sourceSCCScalaJSetWrapper[V]{s}
   set,ok:=sw.toSet(ops);return ok&&b.addOne(set)
 }){return nil,false}
 return b,true
}
func sourceSCCMutuallyRecursiveVertices[V,E any](g *sourceSCCGraph[V,E],law *sourceSCCJavaKeyLaw[V],present *sourceSCCJavaPresent,ops *scalachamp.Ops[V])(sourcewriterlist.List[scalachamp.Set[V]],bool){
 var no sourcewriterlist.List[scalachamp.Set[V]]
 inspector,ok:=sourceNewSCCKosaraju(g,law,present);if !ok{return no,false}
 sets,ok:=inspector.connectedSets();if !ok{return no,false}
 wrapper:=&sourceSCCScalaJListWrapper[V]{sets}
 mapped,ok:=wrapper.mapToSet(ops);if !ok{return no,false}
 return mapped.toSeq()
}
