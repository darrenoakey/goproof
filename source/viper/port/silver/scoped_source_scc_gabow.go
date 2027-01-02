// JGraphT 1.5.0 GabowStrongConnectivityInspector pinned source,
// EPL-2.0 or LGPL-2.1-or-later. OpenJDK 21+35 collection source
// logical operations only; physical Java backing/publication held.
package silver

func sourceNewSCCJDKDequeCapacity[A any](n int32)(*sourceSCCJDKDeque[A],bool){
    // Original ArrayDeque(int) selected normal capacity branch.
    if n>1<<26{return nil,false};capacity:=int(n)+1;if n<1{capacity=1}
    return &sourceSCCJDKDeque[A]{elements:make([]*A,capacity)},true
}
func(q *sourceSCCJDKDeque[A])size()int32{
    n:=q.tail-q.head;if n<0{n+=len(q.elements)};return int32(n)
}
func(q *sourceSCCJDKDeque[A])getLast()(*A,bool){
    v:=q.elements[sourceSCCJDKDec(q.tail,len(q.elements))];return v,v!=nil
}
type sourceGabowInteger struct{self *sourceGabowInteger;value int32;owner any}
type sourceGabowIntegerWitness struct{
    self *sourceGabowIntegerWitness
    box func(int32)(*sourceGabowInteger,bool)
    known func(any,int32)bool
}
func(w *sourceGabowIntegerWitness)valid()bool{return w!=nil&&w.self==w&&w.box!=nil&&w.known!=nil}
func(w *sourceGabowIntegerWitness)boxed(v int32)(*sourceGabowInteger,bool){
    b,k:=w.box(v);return b,k&&b!=nil&&b.self==b&&b.value==v&&b.owner!=nil&&w.known(b.owner,v)
}
func(w *sourceGabowIntegerWitness)unbox(b *sourceGabowInteger)(int32,bool){
    if b==nil||b.self!=b||b.owner==nil||!w.known(b.owner,b.value){return 0,false};return b.value,true
}
type sourceGabowVertexNumber[V any]struct{vertex V;number int32}
func(d *sourceGabowVertexNumber[V])setNumber(n int32,w *sourceGabowIntegerWitness)(*sourceGabowInteger,bool){
    d.number=n
    // Original setNumber returns Integer: autobox even where ignored.
    return w.boxed(n)
}
type sourceSCCGabow[V,E any]struct{
    graph *sourceSCCGraph[V,E];law *sourceSCCJavaKeyLaw[V];present *sourceSCCJavaPresent;integers *sourceGabowIntegerWitness
    stack *sourceSCCJDKDeque[sourceGabowVertexNumber[V]]
    vertexToVertexNumber *sourceSCCJavaHashMap[V,*sourceGabowVertexNumber[V]]
    b *sourceSCCJDKDeque[sourceGabowInteger]
    c int32
    sets *sourceSCCJDKVector[*sourceSCCJavaSet[V]]
    unavailable bool
}
func sourceNewSCCGabow[V,E any](g *sourceSCCGraph[V,E],law *sourceSCCJavaKeyLaw[V],present *sourceSCCJavaPresent,integers *sourceGabowIntegerWitness)(*sourceSCCGabow[V,E],bool){
    // Original superclass directed graph requirement first, then
    // independent eager default deques (later replaced by sized ones).
    if g==nil||g.requireDirected==nil||!g.requireDirected()||law==nil||present==nil||!integers.valid(){return nil,false}
    s:=&sourceSCCGabow[V,E]{graph:g,law:law,present:present,integers:integers}
    s.stack=sourceNewSCCJDKDeque[sourceGabowVertexNumber[V]]();s.b=sourceNewSCCJDKDeque[sourceGabowInteger]()
    return s,true
}
func(s *sourceSCCGabow[V,E])createVertexNumber()bool{
    vs,k:=s.graph.vertices();if !k||vs==nil||vs.size==nil{return false}
    s.c,k=vs.size();if !k{return false}
    s.vertexToVertexNumber,k=sourceNewSCCJavaHashMap[V,*sourceGabowVertexNumber[V]](s.law,&s.c);if !k{return false}
    vs,k=s.graph.vertices();if !k||vs==nil||vs.each==nil{return false}
    if !vs.each(func(v V)bool{d:=&sourceGabowVertexNumber[V]{vertex:v,number:0};_,_,k:=s.vertexToVertexNumber.put(v,d);return k}){return false}
    s.stack,k=sourceNewSCCJDKDequeCapacity[sourceGabowVertexNumber[V]](s.c);if !k{return false}
    s.b,k=sourceNewSCCJDKDequeCapacity[sourceGabowInteger](s.c);return k
}
func(s *sourceSCCGabow[V,E])lastNumber()(int32,bool){
    b,k:=s.b.getLast();if !k{return 0,false};return s.integers.unbox(b)
}
func(s *sourceSCCGabow[V,E])visit(v *sourceGabowVertexNumber[V])bool{
    if !s.stack.add(v){return false}
    n,k:=v.setNumber(s.stack.size()-1,s.integers);if !k||!s.b.add(n){return false}
    edges,k:=s.graph.outgoing(v.vertex);if !k||edges==nil||edges.each==nil{return false}
    if !edges.each(func(e E)bool{
        target,k:=s.graph.target(e);if !k{return false}
        w,found,k:=s.vertexToVertexNumber.get(target);if !k||!found||w==nil{return false}
        // Preserve original number==0 predicate even on original root.
        if w.number==0{return s.visit(w)}
        for{
            value:=w.number;last,k:=s.lastNumber();if !k{return false};if value>=last{break}
            if _,k=s.b.removeLast();!k{return false}
        }
        return true
    }){return false}
    // Original new HashSet at this exact point even if not SCC root.
    l,k:=sourceNewSCCJavaSet(s.law,s.present);if !k{return false}
    value:=v.number;last,k:=s.lastNumber();if !k{return false}
    if value==last{
        if _,k=s.b.removeLast();!k{return false}
        s.c++
        for v.number<=s.stack.size()-1{
            r,k:=s.stack.removeLast();if !k{return false}
            if _,k=l.add(r.vertex);!k{return false}
            if _,k=r.setNumber(s.c,s.integers);!k{return false}
        }
        if !s.sets.add(l){return false}
    }
    return true
}
func(s *sourceSCCGabow[V,E])connectedSets()(*sourceSCCJDKVector[*sourceSCCJavaSet[V]],bool){
    if s==nil||s.unavailable{return nil,false}
    if s.sets==nil{
        s.sets=sourceNewSCCJDKVector[*sourceSCCJavaSet[V]]()
        fail:=func()(*sourceSCCJDKVector[*sourceSCCJavaSet[V]],bool){s.unavailable=true;return nil,false}
        if s.graph.vertices==nil||s.graph.outgoing==nil||s.graph.target==nil||!s.createVertexNumber(){return fail()}
        if !s.vertexToVertexNumber.valuesView().each(func(v *sourceGabowVertexNumber[V])bool{
            if v.number==0{return s.visit(v)};return true
        }){return fail()}
        s.vertexToVertexNumber=nil;s.stack=nil;s.b=nil
    }
    return s.sets,true
}
