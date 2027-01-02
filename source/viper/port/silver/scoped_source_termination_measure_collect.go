// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// TerminationDomainTransformer.scala actual measure deepCollect,
// Visitor.reduceTree receiver-family map then current PF then flatten.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationMeasureChildren(n Node)(SourceDomainSeq[Node],bool){
 var no SourceDomainSeq[Node]
 if !sourcePureFunctionNodeOwned(n){return no,false}
 // Previously qualified concrete receiver families from the generated
 // program. Do not project unknown native Nodes or raw Seq.
 switch x:=n.(type){
 case *Function:
    if ScopedSourceGlobalFunctionMarked(x){return SourceDomainSeqList(sourceGlobalFunctionNodes(x)),true}
    if ScopedSourcePureFunctionMarked(x){v,k:=ScopedSourcePureFunctionSubnodes(x);return SourceDomainSeqVector(v),k}
 case *Method:
    if ScopedSourceDefaultMethodMarked(x){v,k:=ScopedSourceDefaultMethodSubnodes(x);return SourceDomainSeqVector(v),k}
    if ScopedSourceLibraryMethodMarked(x){v,k:=sourceLibraryMethodNodes(x);return SourceDomainSeqList(v),k}
 case *Predicate:
    if ScopedSourcePredicateMarked(x){v,k:=ScopedSourcePredicateSubnodes(x);return SourceDomainSeqVector(v),k}
 case *Seqn:
    if ScopedSourceOutlineGeneratedLowerMarked(x){v,k:=ScopedSourceOutlineGeneratedLowerSubnodes(x);return SourceDomainSeqVector(v),k}
    if x.sourceDefaultMethodSeqn!=nil{v,k:=scopedSourceDefaultMethodSubnodes(x);return SourceDomainSeqVector(v),k}
    if ScopedSourceMethodBackAssignmentsMarked(x){v,k:=ScopedSourceMethodBackAssignmentSubnodes(x);return SourceDomainSeqVector(v),k}
 case *MethodCall:
    if ScopedSourceMethodCallVectorsMarked(x){v,k:=ScopedSourceMethodCallSubnodes(x);return SourceDomainSeqVector(v),k}
 case *FuncApp:
    if ScopedSourceFuncAppVectorMarked(x){v,k:=ScopedSourceLowerFuncAppSubnodes(x);return SourceDomainSeqVector(v),k}
 case *PredicateAccess:
    if ScopedSourcePredicateAccessVectorMarked(x){v,k:=ScopedSourceLowerPredicateAccessSubnodes(x);return SourceDomainSeqVector(v),k}
 case *DomainFuncApp:
    if scopedSourceDomainAppVec1Marked(x){v,k:=sourceDomainAppVec1Nodes(x);return SourceDomainSeqVector(v),k}
    if x.sourceDomainApp!=nil{v,k:=ScopedSourceDomainAppSubnodes(x);return SourceDomainSeqVector(v),k}
 case *Forall,*Exists:
    q:=n.(QuantifiedExp)
    if !ScopedSourceLibraryQuantifierMarked(q){v,k:=ScopedSourceLowerQuantifierSubnodes(q);return SourceDomainSeqVector(v),k}
 case *Trigger:
    if ScopedSourceExplicitTriggerMarked(x){v,k:=ScopedSourceExplicitTriggerSubnodes(x);return SourceDomainSeqVector(v),k}
 case *DecreasesTuple:
    o,k:=sourceDecreasesFields(x);if !k{return no,false}
    return sourceDomainConcat(o.nodes,SourceDomainSeqList(sourcewriterlist.Literal[Node](x.Typ())))
 case *DecreasesWildcard:
    if sourceGlobalWildcardKnown(x){return sourceDomainConcat(SourceDomainSeqList(sourcewriterlist.Nil[Node]()),SourceDomainSeqList(sourcewriterlist.Literal[Node](x.Typ())))}
    o,k:=sourceDecreasesFields(x);if !k{return no,false}
    return sourceDomainConcat(o.nodes,SourceDomainSeqList(sourcewriterlist.Literal[Node](x.Typ())))
 case *DecreasesStar:
    if ScopedSourceDecreasesMarked(x){o,k:=sourceDecreasesFields(x);if !k{return no,false};return sourceDomainConcat(o.nodes,SourceDomainSeqList(sourcewriterlist.Literal[Node](x.Typ())))}
    return sourceDomainConcat(SourceDomainSeqList(sourcewriterlist.Nil[Node]()),SourceDomainSeqList(sourcewriterlist.Literal[Node](x.Typ())))
 }
 return sourceTranslatorFinalChildren(n)
}
func sourceTerminationMeasureFlatten(v SourceDomainSeq[SourceDomainSeq[ScopedSourceMeasureTypes]])(SourceDomainSeq[ScopedSourceMeasureTypes],bool){
 var no SourceDomainSeq[ScopedSourceMeasureTypes]
 if !v.known(){return no,false}
 if v.list.Known(){
    out,k:=sourcewriterlist.FlatMapSeq(v.list,func(item SourceDomainSeq[ScopedSourceMeasureTypes])(sourcewriterlist.List[ScopedSourceMeasureTypes],sourcewritervec.SourceWriterEffectVector[ScopedSourceMeasureTypes],bool){return item.list,item.vector,item.known()})
    return SourceDomainSeqList(out),k
 }
 // Actual strict receiver Vector.flatten after complete child map.
 var values []ScopedSourceMeasureTypes
 for i:=0;i<v.vector.Len();i++{
    item:=v.vector.At(i);if !item.known(){return no,false}
    values=append(values,item.values()...)
 }
 out,k:=sourcewritervec.BuildFrom(v.vector,values);return SourceDomainSeqVector(out),k
}
func sourceTerminationMeasureReduce(n Node,active map[Node]bool)(SourceDomainSeq[ScopedSourceMeasureTypes],bool){
 var no SourceDomainSeq[ScopedSourceMeasureTypes]
 if !sourcePureFunctionNodeOwned(n)||active[n]{return no,false};active[n]=true;defer delete(active,n)
 if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){
    terms,k:=sourceGeneratedTriggerTerms(t);if !k{return no,false}
    mapped,k:=sourceTriggerListMap(terms,func(e Exp)(SourceDomainSeq[ScopedSourceMeasureTypes],bool){return sourceTerminationMeasureReduce(e,active)})
    if !k{return no,false}
    // Current PF DecreasesTuple is not defined on Trigger.
    return sourceLegacyVisitorFlatten(mapped)
 }
 if x,ok:=sourceOutlineVisitorMarked(n);ok{
    mapped,k:=sourceOutlineVisitorMap(x,func(c Node)(SourceDomainSeq[ScopedSourceMeasureTypes],bool){return sourceTerminationMeasureReduce(c,active)})
    if !k{return no,false}
    // Current DecreasesTuple PF is not defined for Seqn.
    return sourceTerminationMeasureFlatten(SourceDomainSeqVector(mapped))
 }
 children,k:=sourceTerminationMeasureChildren(n);if !k||!children.known(){return no,false}
 sub,k:=sourceLibrarySeqMap(children,func(c Node)(SourceDomainSeq[ScopedSourceMeasureTypes],bool){return sourceTerminationMeasureReduce(c,active)})
 if !k{return no,false}
 // Original f.isDefinedAt then apply only for DecreasesTuple; complete
 // current tupleExpressions.map before separate child flatten.
 if t,matched:=n.(*DecreasesTuple);matched{
    types,k:=ScopedSourceDecreasesTupleTypes(t);if !k{return no,false}
    one:=sourcewriterlist.Literal(types)
    tail,k:=sourceTerminationMeasureFlatten(sub);if !k{return no,false}
    return sourceDomainConcat(SourceDomainSeqList(one),tail)
 }
 return sourceTerminationMeasureFlatten(sub)
}
func ScopedSourceTerminationMeasureTypes(p *Program)(sourcewriterlist.List[ScopedSourceMeasureTypes],bool){
 roots:=sourcewriterlist.Literal[Node](p)
 return sourcewriterlist.FlatMapSeq(roots,func(n Node)(sourcewriterlist.List[ScopedSourceMeasureTypes],sourcewritervec.SourceWriterEffectVector[ScopedSourceMeasureTypes],bool){
    v,k:=sourceTerminationMeasureReduce(n,make(map[Node]bool));return v.list,v.vector,k&&v.known()
 })
}
