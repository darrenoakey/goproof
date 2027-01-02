// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PredicateAndWandSnapFunctionsContributor analyze retained
// ordered predicate family and actual immutable quantified-wand Set.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourcePaWAnalyzeEffects struct{
 self *sourcePaWAnalyzeEffects;owner *sourceQPPreambleOwner
 snap *sourcePredicateSnapEffects
 structure *silver.ScopedSourceMagicWandStructureWitness
 wandModule *sourceMagicWandIdentifierModuleWitness
 special *sourceSpecialSortModuleWitness
 additional *sourceAdditionalSortEffects
}
func(w *sourcePaWAnalyzeEffects)known(x *DefaultPredicateAndWandSnapFunctionsContributor,p *silver.Program)bool{
 return x!=nil&&sourceQPPreambleKnown(x,x.sourceQP)&&w!=nil&&w.self==w&&w.owner==x.sourceQP&&w.snap.known(w.owner.snap)&&w.structure.Known(p)&&w.wandModule.known()&&w.special.known()&&w.additional.known()
}
func sourcePaWConcatPredicates(left *sourceBuiltinOrderedSet[*silver.Predicate],right silver.SourceDomainSeq[*silver.Predicate])(*sourceBuiltinOrderedSet[*silver.Predicate],bool){
 if !left.known(){return nil,false}
 if l,k:=silver.ScopedSourceSiliconDomainSeqList(right);k{
  it,k:=sourcewriterlist.NewSourceListIterator(l);if !k{return nil,false}
  for{more,k:=it.HasNext();if !k{return nil,false};if !more{return left,true};p,k:=it.Next();if !k{return nil,false};left,k=left.incl(p);if !k{return nil,false}}
 }
 v,k:=silver.ScopedSourceSiliconDomainSeqVector(right);if !k{return nil,false};if v.Len()==0{return left,true}
 it,k:=sourcewritervec.NewSourceFittingVectorIterator(v);if !k{return nil,false}
 for{more,k:=it.HasNext();if !k{return nil,false};if !more{return left,true};p,k:=it.Next();if !k{return nil,false};left,k=left.incl(p);if !k{return nil,false}}
}
func sourcePaWNewPSFAfterCompanion(sort Sort,name string,w *sourceAdditionalSortEffects)(Sort,bool){
 if !sourceSortKnown(sort)||!w.known(){return nil,false}
 // Original fresh concrete primary after already captured companion,
 // then independent eager Identifier module and interpolation.
 x:=&PredicateSnapFunction{codomainSort:sort,predName:name}
 m,k:=sourceIdentifierModule(w.ids);if !k{return nil,false};id,k:=sourceIdentifierApply(m,"PSF["+name+"]",w.ids);if !k{return nil,false}
 return sourceAttachCompositeSort(x,&x.sortBase,"PredicateSnapFunction",id,sort,nil,name)
}
func sourcePaWAnalyzeFieldsAndSorts(x *DefaultPredicateAndWandSnapFunctionsContributor,p *silver.Program,w *sourcePaWAnalyzeEffects)bool{
 if !w.known(x,p){return false};o:=w.owner
 if !silver.ScopedSourceSiliconPaWVisit(p,func(pred *silver.Predicate)bool{
  // Original previously completed val predicate, then receiver.
  current:=o.predicates;r,k:=current.incl(pred);if !k{return false};o.predicates=r;return true
 },func(deferred func()(silver.SourceDomainSeq[*silver.Predicate],bool))bool{
  current:=o.predicates;seq,k:=deferred();if !k{return false};r,k:=sourcePaWConcatPredicates(current,seq);if !k{return false};o.predicates=r;return true
 }){return false}
 // Original QuantifiedPermissions result then independent strict
 // .map(MagicWandIdentifier(_,program)) and immutable toSet identity.
 structures,k:=silver.ScopedSourceSiliconQuantifiedWands(p,p,w.structure.Structure);if !k{return false}
 keys,k:=scalachamp.NewOps(sourceMagicWandIdentifierHash,sourceMagicWandIdentifierEqual,func(a,b *MagicWandIdentifier)(bool,bool){return a==b,sourceMagicWandIdentifierKnown(a)&&sourceMagicWandIdentifierKnown(b)});if !k{return false}
 ids,k:=scalachamp.SourceSetMapActual(structures,keys,func(wand *silver.MagicWand)(*MagicWandIdentifier,bool){
  m,k:=sourceMagicWandIdentifierModule(w.wandModule);if !k{return nil,false};return sourceMagicWandIdentifierApply(m,wand,p,w.structure,w.wandModule)
 });if !k{return false};o.wandIds=ids;o.wandIdsKnown=true
 // Original independent ordered predicate map (left family retained).
 predicates,k:=sourceBuiltinOrderedMap(o.predicates,o.w.sorts,func(pred *silver.Predicate)(Sort,bool){
  if !w.additional.companion("PredicateSnapFunction"){return nil,false}
  snap,k:=sourcePredicateSnapGet(o.snap,pred,w.snap);if !k{return nil,false}
  name,k:=silver.ScopedSourceSiliconPredicateSnapName(pred);if !k{return nil,false}
  return sourcePaWNewPSFAfterCompanion(snap.sort,name,w.additional)
 });if !k{return false}
 // Actual collectedWandIdentifiers immutable Set map complete
 // before original left ordered concat.
 sortKeys,k:=scalachamp.NewOps(sourceSortHash,sourceSortEqual,func(a,b Sort)(bool,bool){return a==b,sourceSortKnown(a)&&sourceSortKnown(b)});if !k{return false}
 wands,k:=scalachamp.SourceSetMapActual(o.wandIds,sortKeys,func(id *MagicWandIdentifier)(Sort,bool){
  if !w.additional.companion("PredicateSnapFunction"){return nil,false}
  snap,k:=sourceSpecialSort("MagicWandSnapFunction",w.special);if !k{return nil,false}
  name,k:=sourceMagicWandIdentifierString(id);if !k{return nil,false};return sourcePaWNewPSFAfterCompanion(snap,name,w.additional)
 });if !k{return false}
 it,k:=scalachamp.NewSourceSetIterator(wands);if !k{return false}
 for{more,k:=it.HasNext();if !k{return false};if !more{break};s,k:=it.Next();if !k{return false};predicates,k=predicates.incl(s);if !k{return false}}
 o.sorts=predicates;return true
}
