// JGraphT 1.5.0 CycleDetector.java / DepthFirstIterator.java /
// CrossComponentIterator.java selected rooted, listener-free traversal.
// Copyright Contributors to the JGraphT project. SPDX-License-Identifier:
// EPL-2.0 OR LGPL-2.1-or-later. Actual rooted ProbeIterator algorithm,
// not SCC equivalence; Java collection backing remains a projection.
package jgrapht

type sourceVisitColor uint8
const (
 sourceWhite sourceVisitColor=iota+1
 sourceGray
 sourceBlack
)
type sourceProbeStackEntry struct{vertex string;sentinel bool}
type SourceRootedCycleSet struct{self *SourceRootedCycleSet;ordered []string;members map[string]bool}
func(s *SourceRootedCycleSet)Known()bool{return s!=nil&&s.self==s&&s.members!=nil}
func(s *SourceRootedCycleSet)IsEmpty()bool{return s.Known()&&len(s.ordered)==0}
func(s *SourceRootedCycleSet)Each(f func(string)bool)bool{
 if !s.Known()||f==nil{return false}
 for _,v:=range s.ordered{if !f(v){return false}};return true
}
func(s *SourceRootedCycleSet)add(v string){
 if !s.members[v]{s.members[v]=true;s.ordered=append(s.ordered,v)}
}
type sourceRootedProbe struct{
 graph *DefaultDirectedGraph[string]
 root string
 pending bool
 seen map[string]sourceVisitColor
 stack []sourceProbeStackEntry
 path []string
 cycle *SourceRootedCycleSet
}
func(p *sourceRootedProbe)encounter(v string){
 p.seen[v]=sourceWhite;p.stack=append(p.stack,sourceProbeStackEntry{vertex:v})
}
func(p *sourceRootedProbe)recordFinish()bool{
 if len(p.stack)==0{return false}
 last:=p.stack[len(p.stack)-1];p.stack=p.stack[:len(p.stack)-1]
 if last.sentinel{return false}
 p.seen[last.vertex]=sourceBlack;return true // no listeners
}
func(p *sourceRootedProbe)componentExhausted()(bool,bool){
 for{
    if len(p.stack)==0{return true,true}
    if !p.stack[len(p.stack)-1].sentinel{return false,true}
    p.stack=p.stack[:len(p.stack)-1]
    if !p.recordFinish(){return false,false}
 }
}
func(p *sourceRootedProbe)hasNext()(bool,bool){
 if p.pending{p.encounter(p.root);p.pending=false}
 exhausted,known:=p.componentExhausted()
 // CrossComponentIterator rooted: no additional start vertices.
 return !exhausted,known
}
func(p *sourceRootedProbe)containsEdge(a,b string)bool{
 for _,edge:=range p.graph.out[a]{if edge.target==b{return true}}
 return false
}
func(p *sourceRootedProbe)provideNext()(string,bool){
 var v string
 for{
    if len(p.stack)==0{return "",false}
    item:=p.stack[len(p.stack)-1];p.stack=p.stack[:len(p.stack)-1]
    if item.sentinel{if !p.recordFinish(){return "",false};continue}
    v=item.vertex;break
 }
 p.stack=append(p.stack,sourceProbeStackEntry{vertex:v},sourceProbeStackEntry{sentinel:true})
 p.seen[v]=sourceGray
 // ProbeIterator backtracks via graph.containsEdge on actual path,
 // not a parent tree or SCC path.
 for i:=len(p.path)-1;i>=0;i--{
    if p.containsEdge(p.path[i],v){break}
    p.path=p.path[:i]
 }
 p.path=append(p.path,v)
 return v,true
}
func(p *sourceRootedProbe)encounterAgain(v string)bool{
 // DepthFirstIterator superclass WHITE reorder first.
 if p.seen[v]==sourceWhite{
    found:=-1
    for i:=len(p.stack)-1;i>=0;i--{e:=p.stack[i];if !e.sentinel&&e.vertex==v{found=i;break}}
    if found<0{return false}
    copy(p.stack[found:],p.stack[found+1:]);p.stack=p.stack[:len(p.stack)-1]
    p.stack=append(p.stack,sourceProbeStackEntry{vertex:v})
 }
 // Actual rooted ProbeIterator cycleSet test independently of visit
 // color. A previously detected cycle vertex can extend the set.
 if v!=p.root&&!p.cycle.members[v]{return true}
 for _,v:=range p.path{p.cycle.add(v)}
 return true
}
func(p *sourceRootedProbe)next()bool{
 more,known:=p.hasNext();if !known||!more{return false}
 v,known:=p.provideNext();if !known{return false}
 // JGraphT default directed specifics outgoing ArrayUnenforcedSet
 // iteration is edge insertion order. Graph projection is unchanged.
 for _,edge:=range p.graph.out[v]{
    opposite:=edge.target
    if _,seen:=p.seen[opposite];seen{if !p.encounterAgain(opposite){return false}}else{p.encounter(opposite)}
 }
 return true
}
func SourceFindRootedCycles(g *DefaultDirectedGraph[string],root string)(*SourceRootedCycleSet,bool){
 if g==nil||!g.ContainsVertex(root){return nil,false}
 cycle:=&SourceRootedCycleSet{members:make(map[string]bool)}
 cycle.self=cycle
 p:=&sourceRootedProbe{graph:g,root:root,pending:true,seen:make(map[string]sourceVisitColor),cycle:cycle}
 for{
    more,known:=p.hasNext();if !known{return nil,false};if !more{return cycle,true}
    if !p.next(){return nil,false}
 }
}
