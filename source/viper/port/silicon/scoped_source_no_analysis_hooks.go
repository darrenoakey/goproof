// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// AnalysisHooks.scala original no-op singleton and enterNode identity.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceNoAnalysisHooksWitness struct{
 self *sourceNoAnalysisHooksWitness
 module func(*NoAnalysisHooksT)(first,known bool)
}
type sourceNoAnalysisHooksOwner struct{self *NoAnalysisHooksT;base *AnalysisHooksBase;w *sourceNoAnalysisHooksWitness}
func sourceNoAnalysisHooksKnown(x *NoAnalysisHooksT,w *sourceNoAnalysisHooksWitness)bool{
 return x==NoAnalysisHooks&&x.Self()==x&&w!=nil&&w.self==w&&w.module!=nil&&x.sourceNoAnalysis!=nil&&x.sourceNoAnalysis.self==x&&x.sourceNoAnalysis.base==&x.AnalysisHooksBase&&x.sourceNoAnalysis.w==w&&!x.sourceNativeNoAnalysis
}
func sourceNoAnalysisHooksModule(w *sourceNoAnalysisHooksWitness)(*NoAnalysisHooksT,bool){
 if w==nil||w.self!=w||w.module==nil{return nil,false}
 x:=NoAnalysisHooks;first,k:=w.module(x);if !k{return nil,false}
 if first{if x.sourceNoAnalysis!=nil||x.sourceNativeNoAnalysis{return nil,false};x.sourceNoAnalysis=&sourceNoAnalysisHooksOwner{self:x,base:&x.AnalysisHooksBase,w:w}}
 return x,sourceNoAnalysisHooksKnown(x,w)
}
func sourceDefaultDeciderAnalysisHooks(d *DefaultDeciderT,w *sourceNoAnalysisHooksWitness)(*NoAnalysisHooksT,bool){
 if !sourceDefaultDeciderKnown(d){return nil,false};return sourceNoAnalysisHooksModule(w)
}
func sourceNoAnalysisEnterNode(x *NoAnalysisHooksT,analysis *NoopAnalysisInfosT,info silver.Info,node silver.Node,w *sourceNoAnalysisHooksWitness)(*NoopAnalysisInfosT,bool){
 if !sourceNoAnalysisHooksKnown(x,w)||analysis==nil||analysis.sourceNoop==nil||!sourceNoopAnalysisKnown(analysis,analysis.sourceNoop.witness)||info==nil||node==nil{return nil,false}
 // Original default enterNode ignores info/node and returns exact
 // actual incoming analysisInfos; no dependency graph access.
 return analysis,true
}
func(b *AnalysisHooksBase)requireOrdinaryNoAnalysisHooks(){
 if x,k:=b.Self().(*NoAnalysisHooksT);k{
  if x.sourceNoAnalysis!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected NoAnalysisHooks native entry held"})}
  x.sourceNativeNoAnalysis=true
 }
}

// Original AnalysisHooks.withLabel default returns term unchanged.
func sourceNoAnalysisWithLabel(x *NoAnalysisHooksT,t Term,id sourceoption.Option[int32],w *sourceNoAnalysisHooksWitness)(Term,bool){
 if !sourceNoAnalysisHooksKnown(x,w)||!sourcePathNonGlobalTermKnown(t)||!id.Known()||!id.IsEmpty(){return nil,false}
 return t,true
}
