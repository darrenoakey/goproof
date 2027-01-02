// Selected original FunctionData disabled dependency-analysis branch.
package silicon
type sourceFunctionDataAnalysis struct{self *sourceFunctionDataAnalysis;prefix *sourceFunctionDataPrefix;enabled bool;defaultInfo *NoopAnalysisInfosT}
func sourceFunctionDataBuildAnalysis(o *sourceFunctionDataPrefix,config *sourceConfigDependencyWitness,analysis *sourceNoopAnalysisWitness)(*sourceFunctionDataAnalysis,bool){
 if !sourceFunctionDataPrefixKnown(o)||o.arguments==nil||o.analysis!=nil||config==nil||!analysis.known(){return nil,false}
 // Original current Config.isDependencyAnalysisEnabled short-circuit:
 // no function.info or annotation subsystem demand when false.
 c,k:=o.effects.config();if !k||c==nil{return nil,false};enabled,k:=sourceConfigDependencyEnabled(c,config);if !k||enabled{return nil,false}
 info,k:=sourceNoopAnalysisDefault(analysis);if !k{return nil,false}
 a:=&sourceFunctionDataAnalysis{prefix:o,enabled:enabled,defaultInfo:info};a.self=a;o.analysis=a;return a,true
}
