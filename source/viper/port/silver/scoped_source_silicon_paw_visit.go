// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PredicateAndWandSnapFunctionsContributor full Program.visit.
package silver
func sourceSiliconPaWPredicateLookup(p *Program,a *PredicateAccess)(*Predicate,bool){
 if _,k:=sourceProgramPredicateAppArgs(a);!k{return nil,false}
 name:=a.PredicateName();p.PredicatesByName()
 found:=sourceProgramNameGet(&p.sourceProgram.predicatesNames,name);if found.IsEmpty(){return nil,false};return found.Get(),true
}
func sourceSiliconPaWProbe(n Node)(int,bool){
 switch q:=n.(type){
 case *Forall:
  m,k:=sourceQuantifiedPermissionMatch(q);if !k{return 0,false};if m.IsDefined(){if _,yes:=m.Get().access.(*PredicateAccessPredicate);yes{return 1,true}}
  if _,k:=sourceQuantifiedFieldsTriggerSeq(q);!k{return 0,false};return 2,true
 case *Exists:if _,k:=sourceQuantifiedFieldsTriggerSeq(q);!k{return 0,false};return 3,true
 default:return 0,true
 }
}
func sourceSiliconPaWVisit(n Node,p *Program,addOne func(*Predicate)bool,addAll func(func()(SourceDomainSeq[*Predicate],bool))bool)bool{
 matched,k:=sourceSiliconPaWProbe(n);if !k{return false};if matched==0{return true}
 var q QuantifiedExp
 switch x:=n.(type){
 case *Forall:
  m,k:=sourceQuantifiedPermissionMatch(x);if !k{return false}
  if m.IsDefined(){if a,yes:=m.Get().access.(*PredicateAccessPredicate);yes{
   if matched!=1||!ScopedSourcePredicateAccessPredicateAdmitted(a){return false}
   loc,k:=a.Loc().(*PredicateAccess);if !k{return false}
   // Original separate val predicate = program.findPredicate(...)
   // BEFORE independent collectedPredicates receiver update.
   pred,k:=sourceSiliconPaWPredicateLookup(p,loc);return k&&addOne(pred)
  }}
  if matched!=2{return false};q=x
 case *Exists:if matched!=3{return false};q=x
 default:return false
 }
 rule:=&sourceChopperVisitorRule[*PredicateAccess]{defined:func(n Node)bool{_,k:=n.(*PredicateAccess);return k},apply:func(n Node)(*PredicateAccess,bool){a,k:=n.(*PredicateAccess);return a,k&&a!=nil&&sourcePureFunctionNodeOwned(a)}}
 accesses,k:=sourceSiliconQPDeepTriggerAccesses(q,rule);if !k{return false}
 // Original collectedPredicates receiver BEFORE independent full
 // predicateAccesses.map(_.loc(program)), retaining exact Seq family.
 return addAll(func()(SourceDomainSeq[*Predicate],bool){return sourceLibrarySeqMap(accesses,func(a *PredicateAccess)(*Predicate,bool){return sourceSiliconPaWPredicateLookup(p,a)})})
}
func ScopedSourceSiliconPaWVisit(p *Program,addOne func(*Predicate)bool,addAll func(func()(SourceDomainSeq[*Predicate],bool))bool)bool{
 if _,k:=ScopedSourceProgramFieldsOf(p);!k||addOne==nil||addAll==nil{return false}
 return sourceProgramPreorder(p,func(n Node)bool{return sourceSiliconPaWVisit(n,p,addOne,addAll)},make(map[Node]bool))
}
