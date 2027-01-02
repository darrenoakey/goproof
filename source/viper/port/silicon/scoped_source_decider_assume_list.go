// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Decider.scala377–388 selected actual retained List Iterable
// assume, enforceAssumption=false and debug=false.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceDeciderAssumeList(d *DefaultDeciderT,terms sourcewriterlist.List[Term],debug sourceoption.Option[DebugExp],infos *NoopAnalysisInfosT,w *sourceDeciderBranchWitness,definitionDefault func()bool)bool{
 if !w.known(d)||!terms.Known()||!debug.Known()||!debug.IsEmpty()||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness)||definitionDefault==nil{return false}
 // Original filterNot isKnownToBeTrue on actual List, retaining
 // canonical Nil/all-pass/shared suffix according to original filter.
 filtered,k:=sourcewriterlist.FilterQualified(terms,func(t Term)(bool,bool){known,k:=sourceDeciderAssumeKnownTrue(d,t,w.assume);return !known,k});if !k{return false}
 if filtered.IsEmpty(){return true}
 if d.sourceDecider.witness.provider.self_.DebugMode(){return false}
 // Original independent InsertionOrderedSet receiver before filtered
 // List and actual builder/iterator, then omitted default false.
 if !w.assume.terms.module(){return false}
 set,k:=sourceBuiltinOrderedFromActualIterator(w.assume.terms,func()(func()(bool,bool),func()(Term,bool),bool){it,k:=sourcewriterlist.NewSourceListIterator(filtered);if !k{return nil,nil,false};return it.HasNext,it.Next,true})
 if !k||!definitionDefault(){return false}
 // Original assumeWithoutSmokeChecksInternal current config and
 // short circuit; actual layer/prover mutation only in non-infeasible.
 cfg,k:=w.config();if !k||cfg!=w.assume.path.configOwner{return false}
 enabled,k:=w.analyze(cfg);if !k{return false}
 if enabled{p,k:=d.Pcs().(*LayeredPathConditionStack);if !k||!w.assume.path.known(p){return false};infeasible,k:=sourcePathStackMarkedInfeasible(p);if !k{return false};if infeasible{return true}}
 base,k:=sourceDeciderAssumeBase(d);if !k||base.config!=cfg{return false}
 return sourceDeciderAssumeAfterGate(d,set,w.assume)
}
