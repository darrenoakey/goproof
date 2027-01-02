// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual original FVF analyzer and declaration callbacks, retained
// same concrete Main contributor and same selected source witnesses.
package silicon
import "gobra-direct/viper/silver"
type sourceMainFVFPreambleBinding struct{
 self *sourceMainFVFPreambleBinding
 owner *sourceMainPreambleAnalysisEffects
 actual *DefaultFieldValueFunctionsContributor
 blocks *sourceFVFBlockEffects
 emission *sourceFVFEmitEffects
}
func sourceMainBindFVFPreamble(v *DefaultMainVerifierImpl,w *sourceMainPreambleAnalysisEffects,b *sourceMainFVFPreambleBinding)bool{
 if v==nil||!sourceMainVerifierKnown(&v.DefaultMainVerifierBase)||!w.known(v)||b==nil||b.self!=b||b.owner!=w||w.fvfBinding!=nil||b.actual!=v.sourceMain.fvf||!b.blocks.known(b.actual)||b.emission==nil||b.emission.self!=b.emission||b.emission.owner!=b.actual.sourceQP||b.emission.blocks!=b.blocks||b.emission.wrappers!=w.wrappers||b.emission.factories!=v.sourceMain.w.factories||b.emission.wrap==nil{return false}
 analyze,declareSorts,sortsAfterAnalysis,declareSymbols,emitAxioms:=w.analyze,w.declareSorts,w.sortsAfterAnalysis,w.declareSymbols,w.emitAxioms
 w.analyze=func(component any,p *silver.Program)bool{
  if x,k:=component.(*DefaultFieldValueFunctionsContributor);k{return x==b.actual&&sourceFVFAnalyze(x,p,b.blocks)}
  return analyze(component,p)
 }
 w.declareSorts=func(component any,sink ProverLike)bool{
  if x,k:=component.(*DefaultFieldValueFunctionsContributor);k{s,k:=sink.(*DefaultAllProversT);return k&&x==b.actual&&sourceFVFDeclareSorts(x,s,b.emission)}
  return declareSorts(component,sink)
 }
 w.sortsAfterAnalysis=func(component any)(sourceMainSortIterable,bool){
  if x,k:=component.(*DefaultFieldValueFunctionsContributor);k{if x!=b.actual{return sourceMainSortIterable{},false};return sourceFVFGetSorts(x)}
  return sortsAfterAnalysis(component)
 }
 w.declareSymbols=func(component any,sink ProverLike)bool{
  if x,k:=component.(*DefaultFieldValueFunctionsContributor);k{s,k:=sink.(*DefaultAllProversT);return k&&x==b.actual&&sourceFVFEmitBlocks(x,s,b.emission,false)}
  return declareSymbols(component,sink)
 }
 w.emitAxioms=func(component any,sink ProverLike)bool{
  if x,k:=component.(*DefaultFieldValueFunctionsContributor);k{s,k:=sink.(*DefaultAllProversT);return k&&x==b.actual&&sourceFVFEmitBlocks(x,s,b.emission,true)}
  return emitAxioms(component,sink)
 }
 w.fvfBinding=b;return true
}
