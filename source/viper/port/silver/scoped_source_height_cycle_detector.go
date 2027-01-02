// JGraphT1.5.0 CycleDetector/DepthFirstIterator/CrossComponentIterator,
// EPL-2.0 OR LGPL-2.1-or-later. Selected unrooted listener-free yes/no
// ProbeIterator source algorithm; physical VM/static objects held.
package silver

type sourceHeightProbeSentinel struct{self *sourceHeightProbeSentinel;owner any}
type sourceHeightVisitColor struct{self *sourceHeightVisitColor;name string;owner any}
type sourceHeightCycleWitness struct{
    self *sourceHeightCycleWitness
    detectorClass,probeClass,cycleException func()bool
    sentinel func()(*sourceHeightProbeSentinel,bool)
    color func(string)(*sourceHeightVisitColor,bool)
    sentinelKnown func(any)bool
    colorKnown func(any,string)bool
    retainedSentinel *sourceHeightProbeSentinel
    retainedColors [3]*sourceHeightVisitColor
}
func(w *sourceHeightCycleWitness)known()bool{return w!=nil&&w.self==w&&w.detectorClass!=nil&&w.probeClass!=nil&&w.cycleException!=nil&&w.sentinel!=nil&&w.color!=nil&&w.sentinelKnown!=nil&&w.colorKnown!=nil}
func(w *sourceHeightCycleWitness)sentinelValue()(*sourceHeightProbeSentinel,bool){
    v,k:=w.sentinel();if !k||v==nil||v.self!=v||!w.sentinelKnown(v.owner){return nil,false}
    if w.retainedSentinel==nil{w.retainedSentinel=v};return v,w.retainedSentinel==v
}
func(w *sourceHeightCycleWitness)colorValue(name string)(*sourceHeightVisitColor,bool){
    v,k:=w.color(name);if !k||v==nil||v.self!=v||v.name!=name||!w.colorKnown(v.owner,name){return nil,false}
    var i int;switch name{case "WHITE":i=0;case "GRAY":i=1;case "BLACK":i=2;default:return nil,false}
    if w.retainedColors[i]==nil{w.retainedColors[i]=v};return v,w.retainedColors[i]==v
}
type sourceHeightProbeEntry struct{vertex *sourceHeightSCCWrapper;sentinel *sourceHeightProbeSentinel}
type sourceHeightCCEvent struct{source any;kind int32}
type sourceHeightProbeIterator struct{
    self *sourceHeightProbeIterator;base *sourceHeightAbstractIterator;witness *sourceHeightCycleWitness
    ccFinished,ccStarted *sourceHeightCCEvent
    seen *sourceSCCJavaHashMap[*sourceHeightSCCWrapper,*sourceHeightVisitColor]
    entireGraphVertexIterator *sourceGraphUnmodifiableIterator[*sourceHeightSCCWrapper]
    startVertex *sourceHeightSCCWrapper
    state int32
    stack *sourceSCCJDKDeque[sourceHeightProbeEntry]
    path *sourceHeightProbePath
    cycle bool
}
func sourceNewHeightProbeIterator(g *sourceHeightGraph[*sourceHeightSCCWrapper],present *sourceSCCJavaPresent,w *sourceHeightCycleWitness)(*sourceHeightProbeIterator,bool){
    if !w.known()||!w.probeClass(){return nil,false}
    p:=&sourceHeightProbeIterator{witness:w};p.self=p
    // Original CrossComponentIterator(super(g)) then two independent
    // cc events, fresh seen HashMap and initial before-component state.
    base,k:=sourceHeightAbstractIteratorInit(p,g,present);if !k{return nil,false};p.base=base
    p.ccFinished=&sourceHeightCCEvent{p,32};p.ccStarted=&sourceHeightCCEvent{p,31}
    p.seen,k=sourceNewSCCJavaHashMap[*sourceHeightSCCWrapper,*sourceHeightVisitColor](g.law,nil);if !k{return nil,false}
    p.state=1
    // startVertex null -> startVertices null -> crossComponentTraversal true.
    // Actual getEntireGraphVertexIterator lazily creates persistent view iterator.
    p.base.crossComponent=true
    vs,k:=g.vertices();if !k||vs==nil||vs.iterator==nil{return nil,false}
    p.entireGraphVertexIterator=vs.iterator();if p.entireGraphVertexIterator==nil{return nil,false}
    if p.entireGraphVertexIterator.hasNext(){
        p.startVertex,k=p.entireGraphVertexIterator.next();if !k{return nil,false}
        exists,k:=g.containsVertex(p.startVertex);if !k||!exists{return nil,false}
    }
    // Actual DepthFirstIterator eager stack after superclass, then
    // ProbeIterator path default ArrayList, cycleSet/root both null.
    p.stack=sourceNewSCCJDKDeque[sourceHeightProbeEntry]()
    p.path=sourceNewHeightProbePath()
    return p,true
}
func(p *sourceHeightProbeIterator)putColor(v *sourceHeightSCCWrapper,name string)bool{
    c,k:=p.witness.colorValue(name);if !k{return false}
    _,_,k=p.seen.put(v,c);return k
}
func(p *sourceHeightProbeIterator)encounter(v *sourceHeightSCCWrapper)bool{
    if !p.putColor(v,"WHITE"){return false}
    return p.stack.add(&sourceHeightProbeEntry{vertex:v})
}
func(p *sourceHeightProbeIterator)encounterStart()bool{
    if p.startVertex==nil{return true}
    if !p.encounter(p.startVertex){return false};p.startVertex=nil;return true
}
func(p *sourceHeightProbeIterator)isSentinel(e *sourceHeightProbeEntry)(bool,bool){
    s,k:=p.witness.sentinelValue();if !k||e==nil{return false,false}
    if e.sentinel==nil{return false,sourceHeightSCCWrapperKnown(e.vertex)}
    return e.sentinel==s,e.vertex==nil&&e.sentinel==s
}
func(p *sourceHeightProbeIterator)recordFinish()bool{
    v,k:=p.stack.removeLast();if !k||v.sentinel!=nil||!sourceHeightSCCWrapperKnown(v.vertex){return false}
    if !p.putColor(v.vertex,"BLACK"){return false}
    return p.base.nListeners==0
}
func(p *sourceHeightProbeIterator)exhausted()(bool,bool){
    for{
        if p.stack.empty(){return true,true}
        e,k:=p.stack.getLast();if !k{return false,false}
        sentinel,k:=p.isSentinel(e);if !k{return false,false}
        if !sentinel{return false,true}
        if _,k=p.stack.removeLast();!k||!p.recordFinish(){return false,false}
    }
}
func(p *sourceHeightProbeIterator)hasNext()(bool,bool){
    if p==nil||p.self!=p||p.base.nListeners!=0||!p.encounterStart(){return false,false}
    empty,k:=p.exhausted();if !k{return false,false}
    if !empty{return true,true}
    if p.state==2{p.state=3}
    it:=p.entireGraphVertexIterator
    for it!=nil&&it.hasNext(){
        v,k:=it.next();if !k{return false,false}
        exists,k:=p.base.graph.containsVertex(v);if !k||!exists{return false,false}
        seen,k:=p.seen.containsKey(v);if !k{return false,false}
        if !seen{if !p.encounter(v){return false,false};p.state=1;return true,true}
    }
    return false,true
}
func(p *sourceHeightProbeIterator)containsEdge(a,b *sourceHeightSCCWrapper)(bool,bool){
    // AbstractGraph.containsEdge -> getEdge -> actual fresh Pair lookup.
    es,_,k:=p.base.graph.index.get(&sourceGraphPair[*sourceHeightSCCWrapper]{a,b});if !k{return false,false}
    if es==nil||es.size==0{return false,true}
    _,found,k:=es.first();return found,k
}
func(p *sourceHeightProbeIterator)provideNext()(*sourceHeightSCCWrapper,bool){
    var v *sourceHeightSCCWrapper
    for{
        item,k:=p.stack.removeLast();if !k{return nil,false}
        sentinel,k:=p.isSentinel(item);if !k{return nil,false}
        if sentinel{if !p.recordFinish(){return nil,false};continue}
        v=item.vertex;break
    }
    if !p.stack.add(&sourceHeightProbeEntry{vertex:v}){return nil,false}
    marker,k:=p.witness.sentinelValue();if !k||!p.stack.add(&sourceHeightProbeEntry{sentinel:marker}){return nil,false}
    if !p.putColor(v,"GRAY"){return nil,false}
    // Original ProbeIterator override after superclass: backtrack actual
    // graph.containsEdge(path.get(i),v) then remove last while absent.
    for i:=p.path.size-1;i>=0;i--{
        prior,k:=p.path.at(i);if !k{return nil,false}
        edge,k:=p.containsEdge(prior,v);if !k{return nil,false};if edge{break}
        if !p.path.remove(i){return nil,false}
    }
    return v,p.path.add(v)
}
func(p *sourceHeightProbeIterator)encounterAgain(v *sourceHeightSCCWrapper)bool{
    // Original DepthFirstIterator superclass WHITE reorder, before probe.
    color,found,k:=p.seen.get(v);if !k||!found||color==nil{return false}
    white,k:=p.witness.colorValue("WHITE");if !k{return false}
    if color==white{
        query:=&sourceHeightProbeEntry{vertex:v}
        found,k:=p.stack.removeLastOccurrence(query,func(a,b *sourceHeightProbeEntry)(bool,bool){
            if a==nil||a.vertex==nil||b==nil{return false,false}
            if b.sentinel!=nil{return false,true} // actual vertex.equals(non-Set) no-match
            return sourceHeightSCCWrapperEqual(a.vertex,b.vertex)
        });if !k||!found||!p.stack.add(query){return false}
    }
    // ProbeIterator root null uses actual ArrayList.indexOf query-left
    // structural equality regardless of previously observed visit color.
    index,k:=p.path.indexOf(v);if !k{return false}
    if index>=0{
        // Original yes/no throws fresh CycleDetectedException; only that
        // qualified selected class/constructor outcome is caught below.
        if !p.witness.cycleException(){return false};p.cycle=true;return false
    }
    return true
}
func(p *sourceHeightProbeIterator)next()bool{
    if !p.encounterStart(){return false}
    more,k:=p.hasNext();if !k||!more{return false}
    if p.state==1{p.state=2}
    v,k:=p.provideNext();if !k{return false}
    outgoing,k:=p.base.graph.edgesOf(v,false);if !k{return false}
    return outgoing.each(func(edge any)bool{
        other,k:=sourceHeightOpposite(p.base.graph,edge,v);if !k{return false}
        seen,k:=p.seen.containsKey(other);if !k{return false}
        if seen{return p.encounterAgain(other)};return p.encounter(other)
    })
}
func sourceHeightDetectCycles(g *sourceHeightGraph[*sourceHeightSCCWrapper],present *sourceSCCJavaPresent,w *sourceHeightCycleWitness)(bool,bool){
    // Original new CycleDetector(graph) directed guard, then execute
    // (null cycleSet,null root) and repeated hasNext/next.
    if !w.known()||!w.detectorClass()||g==nil||!g.graph.requireDirected(){return false,false}
    p,k:=sourceNewHeightProbeIterator(g,present,w);if !k{return false,false}
    for{
        more,k:=p.hasNext();if !k{return false,false};if !more{return false,true}
        if !p.next(){return p.cycle,p.cycle}
    }
}
