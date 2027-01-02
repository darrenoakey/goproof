// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceConfigDependencyWitness struct{
 self *sourceConfigDependencyWitness;config *Config
 owner func(*Config)bool
 option func(*Config)(*scallop.SourceScallopOption[string],bool)
 lazyKnown bool
}
func(w *sourceConfigDependencyWitness)known(c *Config)bool{return w!=nil&&w.self==w&&c!=nil&&w.config==c&&c.sourceDependency==w&&w.owner!=nil&&w.owner(c)&&w.option!=nil}
func sourceRetainConfigDependency(c *Config,w *sourceConfigDependencyWitness)bool{
 if c==nil||c.sourceDependency!=nil||w==nil||w.self!=w||w.config!=c||w.owner==nil||!w.owner(c)||w.option==nil||w.lazyKnown{return false};c.sourceDependency=w;return true
}
func sourceConfigDependencyEnabled(c *Config,w *sourceConfigDependencyWitness)(bool,bool){
 if !w.known(c){return false,false}
 return c.isDependencyAnalysisEnabled.GetQualified(func()(bool,bool){opt,k:=w.option(c);if !k||opt==nil{return false,false};value,k:=opt.ToOption();if !k{return false,false};w.lazyKnown=true;return value.IsDefined(),true},func(bool)bool{return w.lazyKnown})
}
type sourceNoopAnalysisWitness struct{
 self *sourceNoopAnalysisWitness
 analysisModule func(*AnalysisInfosObjT)bool
 noopAccess func(*NoopAnalysisInfosT)(first,known bool)
}
type sourceNoopAnalysisOwner struct{self *NoopAnalysisInfosT;witness *sourceNoopAnalysisWitness;analysisEnabled bool}
func(w *sourceNoopAnalysisWitness)known()bool{return w!=nil&&w.self==w&&w.analysisModule!=nil&&w.noopAccess!=nil}
func sourceNoopAnalysisKnown(x *NoopAnalysisInfosT,w *sourceNoopAnalysisWitness)bool{
 return x!=nil&&x==NoopAnalysisInfos&&w.known()&&x.sourceNoop!=nil&&x.sourceNoop.self==x&&x.sourceNoop.witness==w&&!x.sourceNoop.analysisEnabled
}
func sourceNoopAnalysisDefault(w *sourceNoopAnalysisWitness)(*NoopAnalysisInfosT,bool){
 if !w.known()||!w.analysisModule(AnalysisInfosObj){return nil,false};return sourceNoopAnalysisModule(w)
}
func sourceNoopAnalysisModule(w *sourceNoopAnalysisWitness)(*NoopAnalysisInfosT,bool){
 if !w.known(){return nil,false};x:=NoopAnalysisInfos
 first,k:=w.noopAccess(x);if !k{return nil,false};if first{if x.sourceNoop!=nil{return nil,false};x.sourceNoop=&sourceNoopAnalysisOwner{self:x,witness:w,analysisEnabled:false}}
 return x,sourceNoopAnalysisKnown(x,w)
}
func(x *NoopAnalysisInfosT)requireValidSourceNoop(){if x.sourceNoop!=nil&&!sourceNoopAnalysisKnown(x,x.sourceNoop.witness){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source NoopAnalysisInfos owner unavailable"})}}
func(x *NoopAnalysisInfosT)requireOrdinaryNoopProjection(){if x.sourceNoop!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source NoopAnalysisInfos native collection/constructor held"})}}
func sourceNoopMissingInfos(x *NoopAnalysisInfosT)(sourcewriterlist.List[string],bool){if x==nil||x.sourceNoop==nil||!sourceNoopAnalysisKnown(x,x.sourceNoop.witness){return sourcewriterlist.List[string]{},false};return sourcewriterlist.Nil[string](),true}
func sourceNoopJoinInfos(x *NoopAnalysisInfosT)(sourcewriterlist.List[*silver.SimpleDependencyAnalysisJoin],bool){if x==nil||x.sourceNoop==nil||!sourceNoopAnalysisKnown(x,x.sourceNoop.witness){return sourcewriterlist.List[*silver.SimpleDependencyAnalysisJoin]{},false};return sourcewriterlist.Nil[*silver.SimpleDependencyAnalysisJoin](),true}
