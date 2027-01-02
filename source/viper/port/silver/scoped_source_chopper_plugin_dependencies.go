// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original PluginAwareEdges Chopper.scala1214–1248.
package silver
import("strings";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceChopperSeqPrepend[A any](v SourceDomainSeq[A],a A)(SourceDomainSeq[A],bool){
 var no SourceDomainSeq[A];if !v.known(){return no,false}
 if v.list.Known(){return SourceDomainSeqList(sourcewriterlist.Cons(a,v.list)),true}
 // Selected actual Vector0/1 prepended, fresh positive logical
 // result; physical large radix transition remains technical.
 if v.vector.Len()>=32{return no,false}
 values:=make([]A,1,v.vector.Len()+1);values[0]=a;for i:=0;i<v.vector.Len();i++{values=append(values,v.vector.At(i))}
 r,k:=sourcewritervec.BuildFrom(v.vector,values);return SourceDomainSeqVector(r),k
}
func sourceChopperPluginDependencies(p *Program,m Member)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){
 var no SourceDomainSeq[*sourceChopperEdge[Vertex]]
 d,domain:=m.(*Domain)
 if !domain{return sourceChopperMemberDependencies(p,m)}
 name:=d.Name();if _,k:=SourceCauseStringEqual(name,name);!k{return no,false}
 // Actual fixed ASCII suffix; logical valid Scala UTF16 strings only.
 if !strings.HasSuffix(name,TerminationPluginConstants.WellFoundedOrderDomainName()){return sourceChopperMemberDependencies(p,m)}
 def,k:=sourceChopperNamedMemberVertex(p,m,false);if !k{return no,false}
 use,k:=sourceChopperNamedMemberVertex(p,m,true);if !k{return no,false}
 domainVertex,k:=sourceChopperNamedMemberVertex(p,d,false);if !k{return no,false}
 f,_,k:=scopedSourceDomainFields(d);if !k{return no,false}
 ax,k:=sourceChopperSeqFlatMap(f.Axioms,func(a DomainAxiom)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){
    v,k:=sourceChopperAxiomVertex(a,d);if !k{return no,false}
    from,k:=sourceChopperDependenciesToChildren(a.Exp(),v);if !k{return no,false}
    to:=sourcewriterlist.Literal(sourceNewChopperEdge(domainVertex,v))
    return SourceDomainSeqList(sourcewriterlist.Concat(from,to)),true
 });if !k{return no,false}
 f,_,k=scopedSourceDomainFields(d);if !k{return no,false}
 fn,k:=sourceChopperSeqFlatMap(f.Functions,func(f *DomainFunc)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){
    v,k:=sourceChopperNamedVertex(9,f.Name());if !k{return no,false}
    from,k:=sourceChopperDependenciesToChildren(f,v);if !k{return no,false}
    to:=sourcewriterlist.Literal(sourceNewChopperEdge(domainVertex,v))
    return SourceDomainSeqList(sourcewriterlist.Concat(from,to)),true
 });if !k{return no,false}
 head:=sourceNewChopperEdge(Vertex(Always),domainVertex)
 usage,k:=sourceDomainConcat(ax,fn);if !k{return no,false}
 usage,k=sourceChopperSeqPrepend(usage,head);if !k{return no,false}
 always:=sourcewriterlist.Literal(sourceNewChopperEdge(def,Vertex(Always)),sourceNewChopperEdge(use,Vertex(Always)))
 return sourceDomainConcat(usage,SourceDomainSeqList(always))
}
