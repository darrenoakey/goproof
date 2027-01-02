// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual original Silicon FieldValueFunctionsContributor trigger visit:
// complete trigger flatMap then independent per-trigger deepCollect,
// then original deferred FieldAccess.field map before ordered-set concat.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceSiliconQPStrictFlatMap[A,B any](seq SourceDomainSeq[A],f func(A)(SourceDomainSeq[B],bool))(SourceDomainSeq[B],bool){
 var no SourceDomainSeq[B];if !seq.known()||f==nil{return no,false}
 if seq.list.Known(){
  r,k:=sourcewriterlist.FlatMapSeqIteratorQualified(seq.list,func(a A)(sourcewriterlist.List[B],sourcewritervec.SourceWriterEffectVector[B],bool){s,k:=f(a);return s.list,s.vector,k&&s.known()});if !k{return no,false};return SourceDomainSeqList(r),true
 }
 r,k:=sourceFittingVectorFlatMap(seq.vector,f);if !k{return no,false};return SourceDomainSeqVector(r),true
}
func sourceSiliconQPDeepCollectReduce[A any](n Node,rule *sourceChopperVisitorRule[A],active map[Node]bool)(SourceDomainSeq[A],bool){
 var no SourceDomainSeq[A]
 if !sourcePureFunctionNodeOwned(n)||active[n]||rule==nil||rule.defined==nil||rule.apply==nil{return no,false}
 active[n]=true;defer delete(active,n)
 // Actual retained selected child receiver, complete map before PF.
 // Legacy generated/outline backing remains separately held here.
 if t,k:=n.(*Trigger);k&&sourceGeneratedTriggerMarked(t){return no,false}
 if _,k:=sourceOutlineVisitorMarked(n);k{return no,false}
 children,k:=sourceTranslatorFinalChildren(n);if !k||!children.known(){return no,false}
 mapped,k:=sourceLibrarySeqMap(children,func(c Node)(SourceDomainSeq[A],bool){return sourceSiliconQPDeepCollectReduce(c,rule,active)});if !k{return no,false}
 if rule.defined(n){
  a,k:=rule.apply(n);if !k{return no,false}
  one:=SourceDomainSeqList(sourcewriterlist.Literal(a))
  others,k:=sourceSiliconQPStrictFlatMap(mapped,func(s SourceDomainSeq[A])(SourceDomainSeq[A],bool){return s,s.known()});if !k{return no,false}
  return sourceDomainConcat(one,others)
 }
 return sourceSiliconQPStrictFlatMap(mapped,func(s SourceDomainSeq[A])(SourceDomainSeq[A],bool){return s,s.known()})
}
func sourceSiliconQPDeepCollect[A any](n Node,rule *sourceChopperVisitorRule[A])(sourcewriterlist.List[A],bool){
 roots:=sourcewriterlist.Literal[Node](n)
 return sourcewriterlist.FlatMapSeqIteratorQualified(roots,func(r Node)(sourcewriterlist.List[A],sourcewritervec.SourceWriterEffectVector[A],bool){v,k:=sourceSiliconQPDeepCollectReduce(r,rule,make(map[Node]bool));return v.list,v.vector,k&&v.known()})
}
func sourceSiliconQPDeepTriggerAccesses[A any](q QuantifiedExp,rule *sourceChopperVisitorRule[A])(SourceDomainSeq[A],bool){
 var no SourceDomainSeq[A]
 triggers,k:=sourceQuantifiedFieldsTriggerSeq(q);if !k{return no,false}
 terms,k:=sourceSiliconQPStrictFlatMap(triggers,sourcePrettyTriggerTerms);if !k{return no,false}
 // Original second separate strict flatMap(e=>e.deepCollect ...) on
 // retained receiver family, independently complete per-expression hits.
 return sourceSiliconQPStrictFlatMap(terms,func(e Exp)(SourceDomainSeq[A],bool){
  hits,k:=sourceSiliconQPDeepCollect(e,rule);if !k{return no,false};return SourceDomainSeqList(hits),true
 })
}
func sourceSiliconFVFProbe(n Node)(int,bool){return sourceQuantifiedFieldProbe(n)}
func sourceSiliconFVFVisit(n Node,addOne func(func()(*Field,bool))bool,addAll func(func()(SourceDomainSeq[*Field],bool))bool)bool{
 matched,k:=sourceSiliconFVFProbe(n);if !k{return false};if matched==0{return true}
 var q QuantifiedExp
 switch x:=n.(type){
 case *Forall:
  // Original independently repeated QP extractor during PF apply.
  parsed,k:=sourceQuantifiedPermissionMatch(x);if !k{return false}
  if parsed.IsDefined(){
   if acc,yes:=parsed.Get().access.(*FieldAccessPredicate);yes{
    return matched==1&&addOne(func()(*Field,bool){return ScopedSourceSiliconSnapshotQPFieldLocation(acc)})
   }
  }
  if matched!=2{return false};q=x
 case *Exists:if matched!=3{return false};q=x
 default:return false
 }
 rule:=&sourceChopperVisitorRule[*FieldAccess]{defined:func(n Node)bool{_,k:=n.(*FieldAccess);return k},apply:func(n Node)(*FieldAccess,bool){x,k:=n.(*FieldAccess);return x,k&&x!=nil&&sourcePureFunctionNodeOwned(x)}}
 accesses,k:=sourceSiliconQPDeepTriggerAccesses(q,rule);if !k{return false}
 // Original collectedFields receiver before independent complete
 // fieldAccesses.map(_.field) and ++=; actual consumer owns that demand.
 return addAll(func()(SourceDomainSeq[*Field],bool){return sourceLibrarySeqMap(accesses,func(a *FieldAccess)(*Field,bool){return ScopedSourceSiliconSnapshotField(a)})})
}
func ScopedSourceSiliconFVFVisit(p *Program,addOne func(func()(*Field,bool))bool,addAll func(func()(SourceDomainSeq[*Field],bool))bool)bool{
 if p==nil||addOne==nil||addAll==nil{return false}
 // Original entire Program.visit, not quantifiedFields' dependency
 // recursion or shallow field trigger selection.
 return sourceProgramPreorder(p,func(n Node)bool{return sourceSiliconFVFVisit(n,addOne,addAll)},make(map[Node]bool))
}
