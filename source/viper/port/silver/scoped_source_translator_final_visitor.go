// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Translator.scala71–74, Visitor.scala139–143/199–201. Actual
// final deepCollect selected source receiver families and complete
// children map BEFORE current PF and separate flatten.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourceTranslatorFinalChildren(n Node)(SourceDomainSeq[Node],bool){
    var no SourceDomainSeq[Node]
    if !sourcePureFunctionNodeOwned(n){return no,false}
    switch x:=n.(type){
    case *PredicateInstance:
        args,k:=sourcePredicateInstanceNodes(x);if !k{return no,false}
        // Original ExtensionExp.extensionSubnodes then independent Typed
        // suffix. PredicateInstance.typ creates a fresh actual DomainType.
        typ,k:=sourcePredicateInstanceType();if !k{return no,false}
        return sourceDomainConcat(SourceDomainSeqList(args),SourceDomainSeqList(sourcewriterlist.Literal[Node](typ)))
    case *Refute:o,k:=sourceRefuteFields(x);if !k{return no,false};return SourceDomainSeqList(o.nodes),true
    case *Program:v,k:=ScopedSourceProgramNodes(x);return SourceDomainSeqList(v),k
    case *Domain:return scopedSourceDomainNodes(x)
    case *DomainFunc:
        if !scopedSourceDomainFuncKnown(x){return no,false}
        o:=x.sourceDomainFunc
        var args SourceDomainSeq[Node]
        if o.parsed{
            v,k:=sourcewriterlist.CovariantView[sourceParsedDomainFuncArg,Node](o.parsedArgs);if !k{return no,false};args=SourceDomainSeqList(v)
        }else if o.vector{
            v,k:=sourcewritervec.CovariantView[*LocalVarDecl,Node](o.arguments);if !k{return no,false};args=SourceDomainSeqVector(v)
        }else{
            v,k:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](o.listArgs);if !k{return no,false};args=SourceDomainSeqList(v)
        }
        // Independent original Typed append, even when args is empty.
        return sourceDomainConcat(args,SourceDomainSeqList(sourcewriterlist.Literal[Node](x.typ)))
    case *Field:
        return SourceDomainSeqList(sourcewriterlist.Literal[Node](x.Typ())),true
    case *Function:
        if ScopedSourceGlobalFunctionMarked(x){if _,k:=scopedSourceGlobalFunctionFields(x);!k{return no,false};return SourceDomainSeqList(sourceGlobalFunctionNodes(x)),true}
        if ScopedSourcePureFunctionMarked(x){v,k:=ScopedSourcePureFunctionSubnodes(x);return SourceDomainSeqVector(v),k}
        v,k:=sourceLibraryFunctionNodes(x);return SourceDomainSeqList(v),k
    case *Predicate:
        if ScopedSourcePredicateMarked(x){v,k:=ScopedSourcePredicateSubnodes(x);return SourceDomainSeqVector(v),k}
        o,k:=sourceParsedPredicateFields(x);if !k||o.partial{return no,false}
        return SourceDomainSeqList(sourceParsedPredicateNodeList(x)),true
    case *Method:
        if x.sourceTerminationMethod!=nil{return sourceTerminationMixedMethodNodes(x)}
        if ScopedSourceDefaultMethodMarked(x){v,k:=ScopedSourceDefaultMethodSubnodes(x);return SourceDomainSeqVector(v),k}
        if ScopedSourceLibraryMethodMarked(x){v,k:=sourceLibraryMethodNodes(x);return SourceDomainSeqList(v),k}
        o,k:=sourceParsedMethodFields(x);if !k||o.partial{return no,false}
        return SourceDomainSeqList(sourceParsedMethodNodeList(x)),true
    case *NamedDomainAxiom:return SourceDomainSeqList(sourcewriterlist.Literal[Node](x.Exp())),true
    case *AnonymousDomainAxiom:return SourceDomainSeqList(sourcewriterlist.Literal[Node](x.Exp())),true
    case *MethodCall:
        if ScopedSourceMethodCallVectorsMarked(x){v,k:=ScopedSourceMethodCallSubnodes(x);return SourceDomainSeqVector(v),k}
    case *While:
        if x.sourceOutlineWhile!=nil{v,k:=sourceControlWhileNodes(x);return SourceDomainSeqList(v),k}
    case *Label:
        if sourceGeneratedLabelMarked(x){invs,k:=sourceGeneratedLabelInvs(x);if !k{return no,false};return sourceDomainCovariant[Exp,Node](invs)}
    case *Seqn:
        if x.sourceTerminationSeqn!=nil{return sourceTerminationMixedSeqnNodes(x)}
        if ScopedSourceOutlineGeneratedLowerMarked(x){v,k:=ScopedSourceOutlineGeneratedLowerSubnodes(x);return SourceDomainSeqVector(v),k}
        if x.sourceDefaultMethodSeqn!=nil{v,k:=scopedSourceDefaultMethodSubnodes(x);return SourceDomainSeqVector(v),k}
        if ScopedSourceMethodBackAssignmentsMarked(x){v,k:=ScopedSourceMethodBackAssignmentSubnodes(x);return SourceDomainSeqVector(v),k}
    case *FuncApp:
        if ScopedSourceFuncAppVectorMarked(x){v,k:=ScopedSourceLowerFuncAppSubnodes(x);return SourceDomainSeqVector(v),k}
    case *PredicateAccess:
        if ScopedSourcePredicateAccessVectorMarked(x){v,k:=ScopedSourceLowerPredicateAccessSubnodes(x);return SourceDomainSeqVector(v),k}
    case *DomainFuncApp:
        if sourceTerminationListMapAppMarked(x){v,k:=sourceTerminationListMapAppNodes(x);return SourceDomainSeqList(v),k}
        if scopedSourceDomainAppVec1Marked(x){v,k:=sourceDomainAppVec1Nodes(x);return SourceDomainSeqVector(v),k}
        if x.sourceDomainApp!=nil{v,k:=ScopedSourceDomainAppSubnodes(x);return SourceDomainSeqVector(v),k}
        if scopedSourceDomainAppMapNMarked(x){return sourceDomainAppMapNNodes(x)}
    case *ForPerm:v,k:=sourceForPermNodes(x);return SourceDomainSeqList(v),k
    case *Forall,*Exists:
        q:=n.(QuantifiedExp)
        if ScopedSourceLibraryQuantifierMarked(q){return sourceLibraryQuantifierNodes(q)}
        v,k:=ScopedSourceLowerQuantifierSubnodes(q);return SourceDomainSeqVector(v),k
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
    v,k:=sourceParsedMethodLabelChildren(n);return SourceDomainSeqList(v),k
}
type sourceTranslatorUnit struct{}
type sourceTranslatorFinalRule func(Node)(bool,bool)
func sourceTranslatorFinalFlatten(v SourceDomainSeq[SourceDomainSeq[sourceTranslatorUnit]])(SourceDomainSeq[sourceTranslatorUnit],bool){
    var no SourceDomainSeq[sourceTranslatorUnit]
    if !v.known(){return no,false}
    if v.list.Known(){
        out,k:=sourcewriterlist.FlatMapSeq(v.list,func(w SourceDomainSeq[sourceTranslatorUnit])(sourcewriterlist.List[sourceTranslatorUnit],sourcewritervec.SourceWriterEffectVector[sourceTranslatorUnit],bool){
            return w.list,w.vector,w.known()
        });return SourceDomainSeqList(out),k
    }
    // Original strict Vector.flatten builder, after complete children
    // map and the current partial function evaluation.
    var values []sourceTranslatorUnit
    for i:=0;i<v.vector.Len();i++{
        item:=v.vector.At(i);if !item.known(){return no,false}
        values=append(values,item.values()...)
    }
    out,k:=sourcewritervec.BuildFrom(v.vector,values);return SourceDomainSeqVector(out),k
}
func sourceTranslatorFinalReduce(n Node,rule sourceTranslatorFinalRule,active map[Node]bool)(SourceDomainSeq[sourceTranslatorUnit],bool){
    var no SourceDomainSeq[sourceTranslatorUnit]
    if active[n]||rule==nil{return no,false}
    active[n]=true;defer delete(active,n)
    // Actual receiver-family subs(n).map(reduceTree(...)).
    if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){
        terms,k:=sourceGeneratedTriggerTerms(t);if !k{return no,false}
        mapped,k:=sourceTriggerListMap(terms,func(e Exp)(SourceDomainSeq[sourceTranslatorUnit],bool){return sourceTranslatorFinalReduce(e,rule,active)})
        if !k{return no,false}
        matched,k:=rule(n);if !k{return no,false}
        if matched{
            singleton:=sourcewriterlist.Literal(sourceTranslatorUnit{})
            flattened,k:=sourceLegacyVisitorFlatten(mapped);if !k{return no,false}
            return sourceDomainConcat(SourceDomainSeqList(singleton),flattened)
        }
        return sourceLegacyVisitorFlatten(mapped)
    }
    if x,ok:=sourceOutlineVisitorMarked(n);ok{
        mapped,k:=sourceOutlineVisitorMap(x,func(c Node)(SourceDomainSeq[sourceTranslatorUnit],bool){return sourceTranslatorFinalReduce(c,rule,active)})
        if !k{return no,false}
        matched,k:=rule(n);if !k{return no,false}
        if matched{
            singleton:=sourcewriterlist.Literal(sourceTranslatorUnit{})
            flattened,k:=sourceTranslatorFinalFlatten(SourceDomainSeqVector(mapped));if !k{return no,false}
            return sourceDomainConcat(SourceDomainSeqList(singleton),flattened)
        }
        return sourceTranslatorFinalFlatten(SourceDomainSeqVector(mapped))
    }
    children,known:=sourceTranslatorFinalChildren(n);if !known||!children.known(){return no,false}
    next:=func(c Node)(SourceDomainSeq[sourceTranslatorUnit],bool){return sourceTranslatorFinalReduce(c,rule,active)}
    var results SourceDomainSeq[SourceDomainSeq[sourceTranslatorUnit]]
    if children.list.Known(){
        v,k:=sourcewriterlist.MapQualified(children.list,next);if !k{return no,false};results=SourceDomainSeqList(v)
    }else{
        v,k:=sourcewritervec.Map(children.vector,next);if !k{return no,false};results=SourceDomainSeqVector(v)
    }
    // Original actual current f.isDefinedAt and apply AFTER children.
    matched,known:=rule(n);if !known{return no,false}
    if matched{
        singleton:=sourcewriterlist.Literal(sourceTranslatorUnit{})
        flattened,k:=sourceTranslatorFinalFlatten(results);if !k{return no,false}
        return sourceDomainConcat(SourceDomainSeqList(singleton),flattened)
    }
    return sourceTranslatorFinalFlatten(results)
}
func sourceTranslatorFinalDeepCollect(p *Program,rule sourceTranslatorFinalRule)(sourcewriterlist.List[sourceTranslatorUnit],bool){
    // Node.deepCollect actual Seq(root) followed by full outer flatMap.
    roots:=sourcewriterlist.Literal[Node](p)
    return sourcewriterlist.FlatMapSeq(roots,func(root Node)(sourcewriterlist.List[sourceTranslatorUnit],sourcewritervec.SourceWriterEffectVector[sourceTranslatorUnit],bool){
        v,k:=sourceTranslatorFinalReduce(root,rule,make(map[Node]bool));return v.list,v.vector,k&&v.known()
    })
}
