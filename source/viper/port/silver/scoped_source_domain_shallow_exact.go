// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original Ast.shallowCollect / Visitor.scala161–178 selected
// source List/fitting Vector child collections and actual PF.lift.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceDomainShallowNode[R any](n Node,lift func(Node)(sourceoption.Option[R],bool),active map[Node]bool)(SourceDomainSeq[R],bool){
    var no SourceDomainSeq[R]
    if !sourcePureFunctionNodeOwned(n)||active[n]||lift==nil{return no,false}
    active[n]=true;defer delete(active,n)
    // Original f.lift application then Option.fold; Some emits fresh
    // singleton List immediately, no subnode demand.
    found,k:=lift(n);if !k||!found.Known(){return no,false}
    if found.IsDefined(){return SourceDomainSeqList(sourcewriterlist.Cons(found.Get(),sourcewriterlist.Nil[R]())),true}
    // Legacy private collections remain technically held; no native
    // fallback inferred from their projected child slices.
    if t,k:=n.(*Trigger);k&&sourceGeneratedTriggerMarked(t){return no,false}
    if _,k:=sourceOutlineVisitorMarked(n);k{return no,false}
    children,k:=sourceTranslatorFinalChildren(n);if !k||!children.known(){return no,false}
    if children.list.Known(){
        values,k:=sourcewriterlist.FlatMapSeqIteratorQualified(children.list,func(c Node)(sourcewriterlist.List[R],sourcewritervec.SourceWriterEffectVector[R],bool){
            v,k:=sourceDomainShallowNode(c,lift,active);return v.list,v.vector,k&&v.known()
        });return SourceDomainSeqList(values),k
    }
    values,k:=sourceFittingVectorFlatMap(children.vector,func(c Node)(SourceDomainSeq[R],bool){return sourceDomainShallowNode(c,lift,active)})
    return SourceDomainSeqVector(values),k
}
func sourceDomainShallowCollect[R any](root Node,lift func(Node)(sourceoption.Option[R],bool))(sourcewriterlist.List[R],bool){
    if lift==nil{return sourcewriterlist.List[R]{},false}
    // Original Ast.shallowCollect starts with fresh one-root Seq and
    // Visitor's actual outer flatMap, not merely unwrapped matched root.
    roots:=sourcewriterlist.Literal[Node](root);active:=make(map[Node]bool)
    return sourcewriterlist.FlatMapSeqIteratorQualified(roots,func(n Node)(sourcewriterlist.List[R],sourcewritervec.SourceWriterEffectVector[R],bool){
        v,k:=sourceDomainShallowNode(n,lift,active);return v.list,v.vector,k&&v.known()
    })
}
