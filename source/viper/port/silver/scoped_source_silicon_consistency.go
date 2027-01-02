// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Silicon Utils.scala288–326 and Silver Visitor.reduceTree.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceSiliconTreeRule[A any]func(Node,func()(SourceDomainSeq[A],bool))(SourceDomainSeq[A],bool)
func sourceSiliconReduce[A any](n Node,rule sourceSiliconTreeRule[A],active map[Node]bool)(SourceDomainSeq[A],bool){
 var no SourceDomainSeq[A];if !sourcePureFunctionNodeOwned(n)||active[n]||rule==nil{return no,false};active[n]=true;defer delete(active,n)
 next:=func(c Node)(SourceDomainSeq[A],bool){return sourceSiliconReduce(c,rule,active)}
 // Original reduceTree strict subs.map: all recursive results
 // complete before outer rule; rule may demand separate flatten.
 if t,k:=n.(*Trigger);k&&sourceGeneratedTriggerMarked(t){
    terms,k:=sourceGeneratedTriggerTerms(t);if !k{return no,false}
    mapped,k:=sourceTriggerListMap(terms,func(e Exp)(SourceDomainSeq[A],bool){return next(e)});if !k{return no,false}
    return rule(n,func()(SourceDomainSeq[A],bool){return sourceLegacyVisitorFlatten(mapped)})
 }
 var mapped SourceDomainSeq[SourceDomainSeq[A]]
 if x,k:=sourceOutlineVisitorMarked(n);k{v,k:=sourceOutlineVisitorMap(x,next);if !k{return no,false};mapped=SourceDomainSeqVector(v)}else{
    children,k:=sourceTranslatorFinalChildren(n);if !k||!children.known(){return no,false};mapped,k=sourceLibrarySeqMap(children,next);if !k{return no,false}
 }
 return rule(n,func()(SourceDomainSeq[A],bool){return sourceChopperSeqFlatMap(mapped,func(x SourceDomainSeq[A])(SourceDomainSeq[A],bool){return x,x.known()})})
}
func sourceSiliconCollectInhale(root Node)(sourcewriterlist.List[*InhaleExhaleExp],bool){
 rule:=func(n Node,flatten func()(SourceDomainSeq[*InhaleExhaleExp],bool))(SourceDomainSeq[*InhaleExhaleExp],bool){
    if ie,ok:=n.(*InhaleExhaleExp);ok{
       pure,k:=sourceQuantifiedPure(ie);if !k{return SourceDomainSeq[*InhaleExhaleExp]{},false}
       if !pure{
          // Original independent PF apply after isDefinedAt, guard
          // re-demands the same selected isPure Lazy.
          pure,k=sourceQuantifiedPure(ie);if !k||pure{return SourceDomainSeq[*InhaleExhaleExp]{},false}
          one:=sourcewriterlist.Literal(ie);rest,k:=flatten();if !k{return SourceDomainSeq[*InhaleExhaleExp]{},false};return sourceDomainConcat(SourceDomainSeqList(one),rest)
       }
    };return flatten()
 }
 roots:=sourcewriterlist.Literal[Node](root)
 return sourcewriterlist.FlatMapSeq(roots,func(n Node)(sourcewriterlist.List[*InhaleExhaleExp],sourcewritervec.SourceWriterEffectVector[*InhaleExhaleExp],bool){r,k:=sourceSiliconReduce(n,rule,make(map[Node]bool));return r.list,r.vector,k&&r.known()})
}
func sourceSiliconUnsupportedInhale(e *InhaleExhaleExp)(VerificationError,bool){
 const message="Silicon currently doesn't support inhale-exhale assertions in certain positions. See Silicon issue #271 for further details."
 r,k:=sourceNewSiliconUnsupported(e,message);if !k{return nil,false};err,k:=sourceNewSiliconInternal(e,r,false);return err,k
}
func sourceSiliconCheckPermissions(root Node)(SourceDomainSeq[VerificationError],bool){
 return sourceSiliconReduce(root,func(n Node,flatten func()(SourceDomainSeq[VerificationError],bool))(SourceDomainSeq[VerificationError],bool){
    var no SourceDomainSeq[VerificationError]
    if epsilon,k:=n.(*EpsilonPerm);k{
       s,k:=sourceTerminationExpString(epsilon);if !k{return no,false}
       message:="Silicon doesn't support the permission expression "+s+"."
       reason,k:=sourceNewSiliconUnsupported(epsilon,message);if !k{return no,false};err,k:=sourceNewSiliconInternal(epsilon,reason,false);if !k{return no,false}
       // Original new error before independent child flatten and +:.
       rest,k:=flatten();if !k{return no,false};return sourceChopperSeqPrepend(rest,VerificationError(err))
    };return flatten()
 },make(map[Node]bool))
}
func sourceSiliconCheckInhale(root Node)(SourceDomainSeq[VerificationError],bool){
 return sourceSiliconReduce(root,func(n Node,flatten func()(SourceDomainSeq[VerificationError],bool))(SourceDomainSeq[VerificationError],bool){
    var no SourceDomainSeq[VerificationError];var out SourceDomainSeq[VerificationError]
    switch x:=n.(type){
    case *Function:
       f,k:=sourceFunctionContractFieldsOf(x);if !k{return no,false}
       collected,k:=sourceChopperSeqFlatMap(f.pres,func(e Exp)(SourceDomainSeq[*InhaleExhaleExp],bool){v,k:=sourceSiliconCollectInhale(e);return SourceDomainSeqList(v),k});if !k{return no,false}
       out,k=sourceLibrarySeqMap(collected,sourceSiliconUnsupportedInhale);if !k{return no,false}
    case *Predicate:
       _,b,k:=sourceProgramPredicateCallFields(x);if !k{return no,false};if b.IsEmpty(){return flatten()}
       _,b,k=sourceProgramPredicateCallFields(x);if !k{return no,false}
       collected,k:=sourceSiliconCollectInhale(b.Get());if !k{return no,false};mapped,k:=sourcewriterlist.MapQualified(collected,sourceSiliconUnsupportedInhale);if !k{return no,false};out=SourceDomainSeqList(mapped)
    default:return flatten()
    }
    rest,k:=flatten();if !k{return no,false};return sourceDomainConcat(out,rest)
 },make(map[Node]bool))
}
// Actual source only: both independent Silicon consistency passes and
// retained List result, separate from native compatibility projection.
func ScopedSourceSiliconConsistencyErrors(p *Program)(sourcewriterlist.List[AbstractError],bool){
 var no sourcewriterlist.List[AbstractError];if _,k:=ScopedSourceProgramFieldsOf(p);!k{return no,false}
 left,k:=sourceSiliconCheckPermissions(p);if !k{return no,false};right,k:=sourceSiliconCheckInhale(p);if !k{return no,false}
 errors,k:=sourceDomainConcat(left,right);if !k||!errors.list.Known(){return no,false};return sourcewriterlist.CovariantView[VerificationError,AbstractError](errors.list)
}
func ScopedSourceSiliconConsistencyFailure(errors sourcewriterlist.List[AbstractError])(*Failure,bool){
 if !errors.Known()||errors.IsEmpty()||!sourcewriterlist.Forall(errors,func(e AbstractError)bool{x,k:=e.(*Internal);return k&&sourceSiliconInternalKnown(x)}){return nil,false}
 return sourceNewVerificationFailure(errors)
}
