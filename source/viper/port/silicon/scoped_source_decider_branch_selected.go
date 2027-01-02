// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Decider.scala290–294/377–388 and PathConditions.scala190–204/578–583,
// actual selected branch condition and empty Iterable assumption.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceDeciderBranchWitness struct{
 self *sourceDeciderBranchWitness
 assume *sourceDeciderAssumeWitness
 config func()(*Config,bool)
 analyze func(*Config)(bool,bool)
 predef,someTerm,someExp,option func()bool
}
func(w *sourceDeciderBranchWitness)known(d *DefaultDeciderT)bool{return w!=nil&&w.self==w&&w.assume.known(d)&&w.config!=nil&&w.analyze!=nil&&w.predef!=nil&&w.someTerm!=nil&&w.someExp!=nil&&w.option!=nil}
func sourceDeciderSetBranchSelected(d *DefaultDeciderT,t Term,te *sourcePathBranchExp,infos *NoopAnalysisInfosT,w *sourceDeciderBranchWitness)bool{
 if !w.known(d)||!sourcePathNonGlobalTermKnown(t)||te==nil||!silver.ScopedSourceSiliconTranslationLeafKnown(te.exp)||!te.old.Known()||!te.old.IsEmpty()||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return false}
 // Original isPathMarkedInfeasible: current config and short-circuit
 // actual PCS only after analyzeInfeasiblePaths.
 cfg,k:=w.config();if !k||cfg!=w.assume.path.configOwner{return false}
 analyze,k:=w.analyze(cfg);if !k{return false}
 if analyze{pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return false};infeasible,k:=sourcePathStackMarkedInfeasible(pcs);if !k{return false};if infeasible{return true}}
 p,k:=d.Pcs().(*LayeredPathConditionStack);if !k||!w.assume.path.known(p){return false}
 // Original two independent layers.head and setter assertions, then
 // actual Some receiver and retained source pair. Raw fields stay held.
 l:=sourcewriterlist.Head(p.sourceStack.layers);if !sourcePathLayerKnown(l)||!w.predef()||!l.sourceLayer.branch.IsEmpty()||!w.someTerm(){return false}
 l.sourceLayer.branch=sourceoption.Some(t)
 l=sourcewriterlist.Head(p.sourceStack.layers);if !sourcePathLayerKnown(l)||!w.predef()||!l.sourceLayer.branchExp.IsEmpty()||!w.someExp(){return false}
 l.sourceLayer.branchExp=sourceoption.Some(te)
 // Original independent Option.when(te._2.isDefined)(te._1), false,
 // then second te._2 and actual original assume selected None/None.
 if !w.option(){return false};if te.old.IsDefined(){return false}
 return sourceDeciderAssumeExpNone(d,t,sourceoption.None[silver.Exp](),te.old,infos,w.assume)
}
func sourceDeciderAssumeEmptyList(d *DefaultDeciderT,terms sourcewriterlist.List[Term],debug sourceoption.Option[DebugExp],infos *NoopAnalysisInfosT,w *sourceDeciderAssumeWitness)bool{
 if !w.known(d)||!terms.Known()||!terms.IsEmpty()||!debug.Known()||!debug.IsEmpty()||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return false}
 // Original enforceAssumption=false selected concrete List.filterNot:
 // Nil remains Nil; no callback or debug getter on empty result.
 return true
}
