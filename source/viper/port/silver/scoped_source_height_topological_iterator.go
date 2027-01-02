// JGraphT1.5.0 TopologicalOrderIterator and AbstractGraphIterator,
// EPL-2.0 OR LGPL-2.1-or-later. OpenJDK21+35 logical collection lower,
// listener/error/physical backing and publication held.
package silver

type sourceHeightTraversalListener struct{marker byte}
type sourceHeightTraversalEvent struct{source any;payload any}
type sourceHeightAbstractIterator struct{
    graph *sourceHeightGraph[*sourceHeightSCCWrapper]
    traversalListeners *sourceSCCJavaSet[*sourceHeightTraversalListener]
    nListeners int32
    reusableEdge,reusableVertex *sourceHeightTraversalEvent
    crossComponent,reuseEvents bool
}
func sourceHeightAbstractIteratorInit(self any,g *sourceHeightGraph[*sourceHeightSCCWrapper],present *sourceSCCJavaPresent)(*sourceHeightAbstractIterator,bool){
    if self==nil||present==nil{return nil,false}
    // Original field LinkedHashSet() => HashSet(16,.75,true)
    // => LinkedHashMap(16,.75) initially no table, threshold16.
    law:=&sourceSCCJavaKeyLaw[*sourceHeightTraversalListener]{
        hash:func(*sourceHeightTraversalListener)(uint32,bool){return 0,false},
        same:func(a,b *sourceHeightTraversalListener)(bool,bool){return a==b,a!=nil&&b!=nil},
        equal:func(*sourceHeightTraversalListener,*sourceHeightTraversalListener)(bool,bool){return false,false},
    }
    m,k:=sourceNewSCCJavaLinkedHashMap[*sourceHeightTraversalListener,*sourceSCCJavaPresent](law);if !k{return nil,false}
    m.threshold=16
    a:=&sourceHeightAbstractIterator{traversalListeners:&sourceSCCJavaSet[*sourceHeightTraversalListener]{m,present},nListeners:0}
    // Original Objects.requireNonNull graph then two independent
    // EventObject source=this/null payload constructors.
    if g==nil||g.self!=g{return nil,false};a.graph=g
    a.reusableEdge=&sourceHeightTraversalEvent{source:self,payload:nil}
    a.reusableVertex=&sourceHeightTraversalEvent{source:self,payload:nil}
    a.crossComponent=true;a.reuseEvents=false
    return a,true
}
func(q *sourceSCCJDKDeque[A])pollFirst()(*A,bool){
    es:=q.elements;h:=q.head;e:=es[h]
    if e!=nil{es[h]=nil;q.head=sourceSCCJDKInc(h,len(es))}
    return e,true
}
func sourceHeightOpposite(g *sourceHeightGraph[*sourceHeightSCCWrapper],edge any,v *sourceHeightSCCWrapper)(*sourceHeightSCCWrapper,bool){
    // Actual Graphs.getOppositeVertex both independent endpoint getters
    // before first v.equals(source), then only if false v.equals(target).
    s,k:=g.endpoint(edge,true);if !k{return nil,false};t,k:=g.endpoint(edge,false);if !k{return nil,false}
    same,k:=sourceHeightSCCWrapperEqual(v,s);if !k{return nil,false};if same{return t,true}
    same,k=sourceHeightSCCWrapperEqual(v,t);if !k||!same{return nil,false};return s,true
}
type sourceHeightModifiableInteger struct{value int32}
type sourceHeightTopologicalIterator struct{
    self *sourceHeightTopologicalIterator
    base *sourceHeightAbstractIterator
    queue *sourceSCCJDKDeque[sourceHeightSCCWrapper]
    inDegreeMap *sourceSCCJavaHashMap[*sourceHeightSCCWrapper,*sourceHeightModifiableInteger]
    remainingVertices int32
    cur *sourceHeightSCCWrapper
    unavailable bool
}
func sourceNewHeightTopologicalIterator(g *sourceHeightGraph[*sourceHeightSCCWrapper],present *sourceSCCJavaPresent)(*sourceHeightTopologicalIterator,bool){
    i:=&sourceHeightTopologicalIterator{};i.self=i
    base,k:=sourceHeightAbstractIteratorInit(i,g,present);if !k{return nil,false};i.base=base
    // Original GraphTests.requireDirected after superclass.
    if !g.graph.requireDirected(){return nil,false}
    // Selected comparator null uses actual ArrayDeque and fresh HashMap.
    i.queue=sourceNewSCCJDKDeque[sourceHeightSCCWrapper]()
    i.inDegreeMap,k=sourceNewSCCJavaHashMap[*sourceHeightSCCWrapper,*sourceHeightModifiableInteger](g.law,nil);if !k{return nil,false}
    vs,k:=g.vertices();if !k||vs==nil||vs.each==nil{return nil,false}
    if !vs.each(func(v *sourceHeightSCCWrapper)bool{
        d:=int32(0)
        incoming,k:=g.edgesOf(v,true);if !k{return false}
        if !incoming.each(func(e any)bool{
            u,k:=sourceHeightOpposite(g,e,v);if !k{return false}
            same,k:=sourceHeightSCCWrapperEqual(v,u);if !k||same{return false} // original illegal self-loop branch held
            d++;return true
        }){return false}
        _,_,k=i.inDegreeMap.put(v,&sourceHeightModifiableInteger{value:d});if !k{return false}
        if d==0{return i.queue.add(v)};return true
    }){return nil,false}
    // Original distinct second graph.vertexSet().size.
    vs,k=g.vertices();if !k||vs==nil||vs.size==nil{return nil,false}
    i.remainingVertices,k=vs.size();return i,k
}
func(i *sourceHeightTopologicalIterator)advance()(*sourceHeightSCCWrapper,bool){
    result,k:=i.queue.pollFirst();if !k{return nil,false}
    if result!=nil{
        g:=i.base.graph
        outgoing,k:=g.edgesOf(result,false);if !k{return nil,false}
        if !outgoing.each(func(e any)bool{
            other,k:=sourceHeightOpposite(g,e,result);if !k{return false}
            inDegree,found,k:=i.inDegreeMap.get(other);if !k||!found||inDegree==nil{return false}
            if inDegree.value>0{inDegree.value--;if inDegree.value==0{return i.queue.add(other)}}
            return true
        }){return nil,false}
        i.remainingVertices--
    }else if i.remainingVertices>0{return nil,false} // original illegal non-DAG held
    return result,true
}
func(i *sourceHeightTopologicalIterator)hasNext()(bool,bool){
    if i==nil||i.self!=i||i.unavailable||i.base.nListeners!=0{return false,false}
    if i.cur!=nil{return true,true}
    cur,k:=i.advance();if !k{i.unavailable=true;return false,false}
    i.cur=cur
    return cur!=nil,true
}
func(i *sourceHeightTopologicalIterator)next()(*sourceHeightSCCWrapper,bool){
    more,k:=i.hasNext();if !k||!more{return nil,false}
    result:=i.cur;i.cur=nil
    return result,true
}
