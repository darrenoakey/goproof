// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala954–957 usages and Visitor.scala139–143/199–203.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceChopperVisitorRule[A any]struct{defined func(Node)bool;apply func(Node)(A,bool)}
func sourceChopperCollectReduce[A any](n Node,stop func(Node)bool,rule *sourceChopperVisitorRule[A],active map[Node]bool)(SourceDomainSeq[A],bool){
 var no SourceDomainSeq[A]
 if !sourcePureFunctionNodeOwned(n)||active[n]||rule==nil||rule.defined==nil||rule.apply==nil{return no,false}
 active[n]=true;defer delete(active,n)
 next:=func(c Node)(SourceDomainSeq[A],bool){return sourceChopperCollectReduce(c,stop,rule,active)}
 var flatten func()(SourceDomainSeq[A],bool)
 // Original reduceTree calls supplied subs then strict source
 // receiver-family map of all children before current PF.
 if stop!=nil&&stop(n){
    empty:=sourcewriterlist.Nil[SourceDomainSeq[A]]()
    flatten=func()(SourceDomainSeq[A],bool){return sourceChopperSeqFlatMap(SourceDomainSeqList(empty),func(x SourceDomainSeq[A])(SourceDomainSeq[A],bool){return x,x.known()})}
 }else if t,k:=n.(*Trigger);k&&sourceGeneratedTriggerMarked(t){
    terms,k:=sourceGeneratedTriggerTerms(t);if !k{return no,false}
    mapped,k:=sourceTriggerListMap(terms,func(e Exp)(SourceDomainSeq[A],bool){return next(e)});if !k{return no,false}
    flatten=func()(SourceDomainSeq[A],bool){return sourceLegacyVisitorFlatten(mapped)}
 }else{
    var mapped SourceDomainSeq[SourceDomainSeq[A]]
    if x,k:=sourceOutlineVisitorMarked(n);k{
       v,k:=sourceOutlineVisitorMap(x,next);if !k{return no,false};mapped=SourceDomainSeqVector(v)
    }else{
       children,k:=sourceTranslatorFinalChildren(n);if !k||!children.known(){return no,false}
       mapped,k=sourceLibrarySeqMap(children,next);if !k{return no,false}
    }
    flatten=func()(SourceDomainSeq[A],bool){return sourceChopperSeqFlatMap(mapped,func(x SourceDomainSeq[A])(SourceDomainSeq[A],bool){return x,x.known()})}
 }
 if rule.defined(n){
    v,k:=rule.apply(n);if !k{return no,false}
    one:=sourcewriterlist.Literal(v)
    rest,k:=flatten();if !k{return no,false}
    return sourceDomainConcat(SourceDomainSeqList(one),rest)
 }
 return flatten()
}
func sourceChopperDeepCollect[A any](n Node,stop func(Node)bool,rule *sourceChopperVisitorRule[A])(sourcewriterlist.List[A],bool){
 roots:=sourcewriterlist.Literal[Node](n)
 return sourcewriterlist.FlatMapSeq(roots,func(node Node)(sourcewriterlist.List[A],sourcewritervec.SourceWriterEffectVector[A],bool){
    r,k:=sourceChopperCollectReduce(node,stop,rule,make(map[Node]bool));return r.list,r.vector,k&&r.known()
 })
}
func sourceChopperUsagesWithStop(n Node,stop func(Node)bool)(sourcewriterlist.List[Vertex],bool){
 rule:=&sourceChopperVisitorRule[SourceDomainSeq[Vertex]]{sourceChopperDirectUsagesDefined,sourceChopperDirectUsagesApply}
 hits,k:=sourceChopperDeepCollect(n,stop,rule);if !k{return sourcewriterlist.List[Vertex]{},false}
 // Original independent n.deepCollect(directUsages).flatten, after
 // complete deep collect, retaining every occurrence/duplicate.
 return sourcewriterlist.FlatMapSeq(hits,func(v SourceDomainSeq[Vertex])(sourcewriterlist.List[Vertex],sourcewritervec.SourceWriterEffectVector[Vertex],bool){return v.list,v.vector,v.known()})
}
func sourceChopperUsages(n Node)(sourcewriterlist.List[Vertex],bool){return sourceChopperUsagesWithStop(n,nil)}
func sourceChopperDependenciesToChildren(n Node,vertex Vertex)(sourcewriterlist.List[*sourceChopperEdge[Vertex]],bool){
 uses,k:=sourceChopperUsages(n);if !k{return sourcewriterlist.List[*sourceChopperEdge[Vertex]]{},false}
 return sourcewriterlist.MapQualified(uses,func(v Vertex)(*sourceChopperEdge[Vertex],bool){
    if !sourceChopperVertexKnown(vertex)||!sourceChopperVertexKnown(v){return nil,false}
    return sourceNewChopperEdge(vertex,v),true
 })
}
