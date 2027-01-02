// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala884–932 Domain axiom/function dependencies.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceChopperQuantifierUsage(q QuantifiedExp)(SourceDomainSeq[Vertex],bool){
 var no SourceDomainSeq[Vertex]
 usage:=func(t *Trigger)(SourceDomainSeq[Vertex],bool){v,k:=sourceChopperUsages(t);return SourceDomainSeqList(v),k}
 var triggers SourceDomainSeq[*Trigger]
 if ScopedSourceLibraryQuantifierMarked(q){
    f,k:=sourceLibraryQuantifierFields(q);if !k{return no,false};triggers=f.triggers
 }else{
    f,k:=scopedSourceLowerQuantifierFields(q);if !k{return no,false}
    if f.listMarked{
       mapped,k:=sourceTriggerListMap(f.triggers,usage);if !k{return no,false}
       for c:=mapped;c!=nil;c=c.tail{if c.head.list.IsEmpty(){v,k:=sourceChopperUsages(q);return SourceDomainSeqList(v),k}}
       return sourceLegacyVisitorFlatten(mapped)
    };triggers=SourceDomainSeqVector(f.vector.lower)
 }
 // Complete strict trigger map, then independent exists, then only
 // one branch: usages of whole q, or original strict flatten.
 mapped,k:=sourceLibrarySeqMap(triggers,usage);if !k{return no,false}
 if !sourceLibrarySeqForall(mapped,func(x SourceDomainSeq[Vertex])bool{return !x.list.IsEmpty()}){v,k:=sourceChopperUsages(q);return SourceDomainSeqList(v),k}
 return sourceChopperSeqFlatMap(mapped,func(x SourceDomainSeq[Vertex])(SourceDomainSeq[Vertex],bool){return x,x.known()})
}
func sourceChopperAxiomDependencies(a DomainAxiom,d *Domain)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){
 var no SourceDomainSeq[*sourceChopperEdge[Vertex]]
 mid,k:=sourceChopperAxiomVertex(a,d);if !k{return no,false}
 from,k:=sourceChopperDependenciesToChildren(a.Exp(),mid);if !k{return no,false}
 outside,k:=sourceChopperUsagesWithStop(a.Exp(),func(n Node)bool{_,k:=n.(QuantifiedExp);return k});if !k{return no,false}
 rule:=&sourceChopperVisitorRule[SourceDomainSeq[Vertex]]{defined:func(n Node)bool{switch n.(type){case *Forall,*Exists:return true};return false},apply:func(n Node)(SourceDomainSeq[Vertex],bool){q,k:=n.(QuantifiedExp);if !k{return SourceDomainSeq[Vertex]{},false};return sourceChopperQuantifierUsage(q)}}
 hits,k:=sourceChopperDeepCollect(a.Exp(),nil,rule);if !k{return no,false}
 qs,k:=sourcewriterlist.FlatMapSeq(hits,func(v SourceDomainSeq[Vertex])(sourcewriterlist.List[Vertex],sourcewritervec.SourceWriterEffectVector[Vertex],bool){return v.list,v.vector,v.known()});if !k{return no,false}
 all:=sourcewriterlist.Concat(outside,qs)
 filtered,k:=sourcewriterlist.FilterQualified(all,func(v Vertex)(bool,bool){
    if x,k:=v.(*Vertices_DomainType);k{t,k:=sourceChopperDomainVertexFields(x);if !k{return false,false};same,k:=SourceCauseStringEqual(t.DomainName(),d.Name());return !same,k};return true,sourceChopperVertexKnown(v)
 });if !k{return no,false}
 to,k:=sourcewriterlist.MapQualified(filtered,func(v Vertex)(*sourceChopperEdge[Vertex],bool){return sourceNewChopperEdge(v,mid),true});if !k{return no,false}
 return SourceDomainSeqList(sourcewriterlist.Concat(from,to)),true
}
func sourceChopperDomainDependencies(d *Domain)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){
 var no SourceDomainSeq[*sourceChopperEdge[Vertex]]
 f,_,k:=scopedSourceDomainFields(d);if !k{return no,false}
 ax,k:=sourceChopperSeqFlatMap(f.Axioms,func(a DomainAxiom)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){return sourceChopperAxiomDependencies(a,d)});if !k{return no,false}
 f,_,k=scopedSourceDomainFields(d);if !k{return no,false}
 fn,k:=sourceChopperSeqFlatMap(f.Functions,func(f *DomainFunc)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){
    vertex,k:=sourceChopperNamedVertex(9,f.Name());if !k{return no,false};out,k:=sourceChopperDependenciesToChildren(f,vertex);return SourceDomainSeqList(out),k
 });if !k{return no,false};return sourceDomainConcat(ax,fn)
}
