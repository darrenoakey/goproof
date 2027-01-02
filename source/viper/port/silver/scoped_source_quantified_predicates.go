// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original QuantifiedPermissions.quantifiedPredicates selected
// dependency traversal and retained mutable LinkedHashSet.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type ScopedSourceQuantifiedLinkedSet[A any]struct{self *ScopedSourceQuantifiedLinkedSet[A];set *sourceQuantifiedLinkedSet[A]}
func sourceNewScopedQuantifiedLinkedSet[A any](hash func(A)(uint32,bool),equal func(A,A)(bool,bool))(*ScopedSourceQuantifiedLinkedSet[A],bool){
 s,k:=sourceNewQuantifiedLinkedSet(hash,equal);if !k{return nil,false}
 o:=&ScopedSourceQuantifiedLinkedSet[A]{set:s};o.self=o
 // Actual factory from(Nil) addAll initial canonical empty iterator.
 i,k:=sourcewriterlist.NewSourceListIterator(sourcewriterlist.Nil[A]());if !k{return nil,false};more,k:=i.HasNext();return o,k&&!more
}
func(s *ScopedSourceQuantifiedLinkedSet[A])Known()bool{return s!=nil&&s.self==s&&s.set.known()}
func(s *ScopedSourceQuantifiedLinkedSet[A])add(v A)bool{if !s.Known(){return false};_,k:=s.set.add(v);return k}
type ScopedSourceQuantifiedLinkedIterator[A any]struct{self *ScopedSourceQuantifiedLinkedIterator[A];owner *ScopedSourceQuantifiedLinkedSet[A];lower *sourceQuantifiedLinkedIterator[A]}
func(s *ScopedSourceQuantifiedLinkedSet[A])Iterator()(*ScopedSourceQuantifiedLinkedIterator[A],bool){
 if !s.Known(){return nil,false};i:=&ScopedSourceQuantifiedLinkedIterator[A]{owner:s,lower:&sourceQuantifiedLinkedIterator[A]{cur:s.set.first}};i.self=i;return i,true
}
func(i *ScopedSourceQuantifiedLinkedIterator[A])HasNext()(bool,bool){if i==nil||i.self!=i||!i.owner.Known()||i.lower==nil{return false,false};return i.lower.hasNext(),true}
func(i *ScopedSourceQuantifiedLinkedIterator[A])Next()(A,bool){var no A;if i==nil||i.self!=i||!i.owner.Known()||i.lower==nil{return no,false};return i.lower.next()}
func sourceQuantifiedPredicateTriggers(q QuantifiedExp,program *Program,set *ScopedSourceQuantifiedLinkedSet[*Predicate])bool{
 triggers,k:=sourceQuantifiedFieldsTriggerSeq(q);if !k{return false}
 terms,k:=sourceSiliconQPStrictFlatMap(triggers,sourcePrettyTriggerTerms);if !k{return false}
 // Original shallow collect of trigger terms only (not PaW deepCollect).
 apply:=func(e Exp)(*Predicate,bool,bool){a,matched:=e.(*PredicateAccess);if !matched{return nil,false,true};p,k:=sourceSiliconPaWPredicateLookup(program,a);return p,true,k}
 if terms.list.Known(){
  hits,k:=sourcewriterlist.CollectQualified(terms.list,apply);if !k{return false};i,k:=sourcewriterlist.NewSourceListIterator(hits);if !k{return false}
  for{more,k:=i.HasNext();if !k{return false};if !more{return true};p,k:=i.Next();if !k||!set.add(p){return false}}
 }
 hits,k:=sourcewritervec.CollectFittingVectorIterator(terms.vector,apply);if !k{return false};if hits.Len()==0{return true}
 i,k:=sourcewritervec.NewSourceFittingVectorIterator(hits);if !k{return false};for{more,k:=i.HasNext();if !k{return false};if !more{return true};p,k:=i.Next();if !k||!set.add(p){return false}}
}
func sourceQuantifiedPredicateVisit(n Node,p *Program,set *ScopedSourceQuantifiedLinkedSet[*Predicate])bool{
 matched,k:=sourceSiliconPaWProbe(n);if !k{return false};if matched==0{return true}
 switch q:=n.(type){
 case *Forall:
  m,k:=sourceQuantifiedPermissionMatch(q);if !k{return false}
  if m.IsDefined(){if a,yes:=m.Get().access.(*PredicateAccessPredicate);yes{
   if matched!=1||!ScopedSourcePredicateAccessPredicateAdmitted(a){return false}
   loc,k:=a.Loc().(*PredicateAccess);if !k{return false};pred,k:=sourceSiliconPaWPredicateLookup(p,loc);return k&&set.add(pred)
  }}
  return matched==2&&sourceQuantifiedPredicateTriggers(q,p,set)
 case *Exists:return matched==3&&sourceQuantifiedPredicateTriggers(q,p,set)
 }
 return false
}
func ScopedSourceSiliconQuantifiedPredicates(root Member,p *Program)(*ScopedSourceQuantifiedLinkedSet[*Predicate],bool){
 if _,k:=ScopedSourceProgramFieldsOf(p);!k{return nil,false}
 set,k:=sourceNewScopedQuantifiedLinkedSet(sourceChopperPredicateHash,sourceChopperPredicateEqual);if !k{return nil,false}
 collect:=func(n Node)bool{return sourceProgramPreorder(n,func(x Node)bool{return sourceQuantifiedPredicateVisit(x,p,set)},make(map[Node]bool))}
 if !sourceQuantifiedDependencyForeach(root,collect,p){return nil,false};return set,true
}
func ScopedSourceSiliconQuantifiedPredicateKnown(p *Predicate)bool{return sourceChopperPredicateKnown(p)}
func ScopedSourceSiliconQuantifiedPredicateHash(p *Predicate)(uint32,bool){return sourceChopperPredicateHash(p)}
func ScopedSourceSiliconQuantifiedPredicateEqual(a,b *Predicate)(bool,bool){return sourceChopperPredicateEqual(a,b)}
