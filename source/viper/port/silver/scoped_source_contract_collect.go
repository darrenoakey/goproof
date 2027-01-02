// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Ast.scala165–175 and Visitor.scala139–143/199–203 actual
// selected source deepCollect returning Node values.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceContractCollectFlatten(v SourceDomainSeq[SourceDomainSeq[Node]])(SourceDomainSeq[Node],bool){
 var no SourceDomainSeq[Node]
 if !v.known(){return no,false}
 if v.list.Known(){r,k:=sourcewriterlist.FlatMapSeq(v.list,func(n SourceDomainSeq[Node])(sourcewriterlist.List[Node],sourcewritervec.SourceWriterEffectVector[Node],bool){return n.list,n.vector,n.known()});return SourceDomainSeqList(r),k}
 var values []Node
 for i:=0;i<v.vector.Len();i++{
    item:=v.vector.At(i);if !item.known(){return no,false}
    if item.list.Known(){item.list.Each(func(n Node){values=append(values,n)})}else{for j:=0;j<item.vector.Len();j++{values=append(values,item.vector.At(j))}}
 }
 out,k:=sourcewritervec.BuildFrom(v.vector,values);return SourceDomainSeqVector(out),k
}
func sourceContractCollectReduce(n Node,match func(Node)bool,active map[Node]bool)(SourceDomainSeq[Node],bool){
 var no SourceDomainSeq[Node]
 if !sourcePureFunctionNodeOwned(n)||active[n]||match==nil{return no,false}
 active[n]=true;defer delete(active,n)
 next:=func(c Node)(SourceDomainSeq[Node],bool){return sourceContractCollectReduce(c,match,active)}
 if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){
    terms,k:=sourceGeneratedTriggerTerms(t);if !k{return no,false}
    mapped,k:=sourceTriggerListMap(terms,func(e Exp)(SourceDomainSeq[Node],bool){return next(e)});if !k{return no,false}
    if match(n){one:=sourcewriterlist.Literal[Node](n);r,k:=sourceLegacyVisitorFlatten(mapped);if !k{return no,false};return sourceDomainConcat(SourceDomainSeqList(one),r)}
    return sourceLegacyVisitorFlatten(mapped)
 }
 var mapped SourceDomainSeq[SourceDomainSeq[Node]]
 if x,ok:=sourceOutlineVisitorMarked(n);ok{
    v,k:=sourceOutlineVisitorMap(x,next);if !k{return no,false};mapped=SourceDomainSeqVector(v)
 }else{
    children,k:=sourceTranslatorFinalChildren(n);if !k||!children.known(){return no,false}
    mapped,k=sourceLibrarySeqMap(children,next);if !k{return no,false}
 }
 // Original current PF is tested only after children.map completes.
 if match(n){one:=sourcewriterlist.Literal[Node](n);r,k:=sourceContractCollectFlatten(mapped);if !k{return no,false};return sourceDomainConcat(SourceDomainSeqList(one),r)}
 return sourceContractCollectFlatten(mapped)
}
func sourceContractDeepCollect(root Node,match func(Node)bool)(sourcewriterlist.List[Node],bool){
 roots:=sourcewriterlist.Literal[Node](root)
 return sourcewriterlist.FlatMapSeq(roots,func(n Node)(sourcewriterlist.List[Node],sourcewritervec.SourceWriterEffectVector[Node],bool){r,k:=sourceContractCollectReduce(n,match,make(map[Node]bool));return r.list,r.vector,k&&r.known()})
}

// Actual Method.labels deepCollectInBody selected Label PF; retained
// erased immutable List covariance, not a second mapped collection.
func sourceMethodLabelsSource(root *Seqn)(sourcewriterlist.List[*Label],bool){
 all,k:=sourceContractDeepCollect(root,func(n Node)bool{_,ok:=n.(*Label);return ok});if !k{return sourcewriterlist.List[*Label]{},false}
 return sourcewriterlist.NarrowView[Node,*Label](all)
}
