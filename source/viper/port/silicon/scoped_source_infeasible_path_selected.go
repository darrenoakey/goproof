// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// InfeasiblePath.scala40–50 selected original canPathBeSkipped false.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceInfeasiblePathWitness struct{self *sourceInfeasiblePathWitness;module func(*InfeasiblePathT)(first,known bool)}
type sourceInfeasiblePathOwner struct{self *InfeasiblePathT;base *SymbolicExecutionRulesBase;w *sourceInfeasiblePathWitness}
func sourceInfeasiblePathKnown(x *InfeasiblePathT,w *sourceInfeasiblePathWitness)bool{return x==InfeasiblePath&&x.Self()==x&&w!=nil&&w.self==w&&w.module!=nil&&x.sourceInfeasible!=nil&&x.sourceInfeasible.self==x&&x.sourceInfeasible.base==&x.SymbolicExecutionRulesBase&&x.sourceInfeasible.w==w&&!x.sourceNativeInfeasible}
func sourceInfeasiblePathModule(w *sourceInfeasiblePathWitness)(*InfeasiblePathT,bool){
 if w==nil||w.self!=w||w.module==nil{return nil,false}
 x:=InfeasiblePath;first,k:=w.module(x);if !k{return nil,false};if first{if x.sourceInfeasible!=nil||x.sourceNativeInfeasible{return nil,false};x.sourceInfeasible=&sourceInfeasiblePathOwner{self:x,base:&x.SymbolicExecutionRulesBase,w:w}}
 return x,sourceInfeasiblePathKnown(x,w)
}
func(x *InfeasiblePathT)requireOrdinarySourceInfeasible(){if x.sourceInfeasible!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected InfeasiblePath native use held"})};x.sourceNativeInfeasible=true}
func sourcePathStackMarkedInfeasible(p *LayeredPathConditionStack)(bool,bool){
 if !sourcePathStackKnown(p){return false,false}
 // Original layers.exists(_.isPathMarkedInfeasible), strict List
 // short circuit before later layer/tail; no allAssumptions inference.
 for rest:=p.sourceStack.layers;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){l:=sourcewriterlist.Head(rest);if !sourcePathLayerKnown(l){return false,false};if l.sourceLayer.infeasible{return true,true}}
 return false,true
}
func sourceInfeasibleCanSkipFalse(x *InfeasiblePathT,v *WorkerVerifierImpl,hasAssertions func()(bool,bool),hasAssumptions bool,analysis func()(*NoopAnalysisInfosT,bool),w *sourceInfeasiblePathWitness)(bool,bool){
 if !sourceInfeasiblePathKnown(x,w)||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase)||hasAssertions==nil||analysis==nil{return false,false}
 // Actual v.decider.isPathMarkedInfeasible then original false guard,
 // no by-name hasAssertions/analysis and no handleInfeasiblePath.
 d,k:=v.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return false,false};pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return false,false}
 skip,k:=sourcePathStackMarkedInfeasible(pcs);if !k||skip{return false,false};_=hasAssumptions
 return false,true
}

// Original skipInfeasiblePaths = !exploreInfeasiblePaths, actual
// Verifier.config.analyzeInfeasiblePaths. No inferred PCS state.
func sourceInfeasibleSkipPaths(x *InfeasiblePathT,v *WorkerVerifierImpl,w *sourceInfeasiblePathWitness,config func()(*Config,bool),analyze func(*Config)(bool,bool))(bool,bool){
 if !sourceInfeasiblePathKnown(x,w)||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase)||config==nil||analyze==nil{return false,false}
 c,k:=config();if !k||c==nil||c!=v.sourceBase.config{return false,false}
 enabled,k:=analyze(c);return !enabled,k
}
