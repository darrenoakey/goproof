// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original retained Main PaW and selected false mask contributor
// actual analyzer/declarations/wrappers/axiom callbacks.
package silicon
import "gobra-direct/viper/silver"
type sourcePaWEmitEffects struct{
 self *sourcePaWEmitEffects;owner *sourceQPPreambleOwner
 program *silver.Program;blocks *sourcePaWBlockEffects
 wrappers *sourceSortWrapperEmitEffects;factories *sourceSelectedFactoryWitness
 wrap func(sourceFVFBlockIterable)bool
}
func(w *sourcePaWEmitEffects)known(x *DefaultPredicateAndWandSnapFunctionsContributor,p *DefaultAllProversT)bool{
 return x!=nil&&p!=nil&&p.Self()==p&&w!=nil&&w.self==w&&w.owner==x.sourceQP&&w.blocks.known(x,w.program)&&w.wrappers.known(p.mainVerifier)&&w.factories.known()&&w.wrap!=nil
}
func sourcePaWDeclareSorts(x *DefaultPredicateAndWandSnapFunctionsContributor,sink *DefaultAllProversT,w *sourcePaWEmitEffects)bool{
 if !w.known(x,sink){return false}
 return x.sourceQP.sorts.foreach(func(s Sort)bool{if !sourceSelectedFactoryModule(SortDeclObj,w.factories){return false};d,k:=sourceSortDeclApply(SortDeclObj,s,w.factories);return k&&sourceAllProversDeclare(sink,d,w.wrappers)})
}
func sourcePaWEmitBlocks(x *DefaultPredicateAndWandSnapFunctionsContributor,sink *DefaultAllProversT,w *sourcePaWEmitEffects,axioms bool)bool{
 if !w.known(x,sink){return false};return sourceQPPreambleEmitBlocks(x.sourceQP,sink,w.wrappers,w.wrap,axioms)
}
type sourceMainPaWMaskBinding struct{
 self *sourceMainPaWMaskBinding;owner *sourceMainPreambleAnalysisEffects
 paw *DefaultPredicateAndWandSnapFunctionsContributor;heap *MaskHeapFunctionsContributor
 pawEmission *sourcePaWEmitEffects;mask *sourceMaskPreambleEffects
}
func sourceMainBindPaWMask(v *DefaultMainVerifierImpl,w *sourceMainPreambleAnalysisEffects,b *sourceMainPaWMaskBinding)bool{
 if v==nil||!sourceMainVerifierKnown(&v.DefaultMainVerifierBase)||!w.known(v)||b==nil||b.self!=b||b.owner!=w||w.qpBinding!=nil||b.paw!=v.sourceMain.paw||b.heap!=v.sourceMain.heap||!b.mask.known(b.heap)||b.mask.wrappers!=w.wrappers{return false}
 e:=b.pawEmission
 if e==nil||e.self!=e||e.owner!=b.paw.sourceQP||!e.blocks.known(b.paw,e.program)||e.wrappers!=w.wrappers||e.factories!=v.sourceMain.w.factories||e.wrap==nil{return false}
 analyze,declareSorts,sortsAfterAnalysis,declareSymbols,emitAxioms:=w.analyze,w.declareSorts,w.sortsAfterAnalysis,w.declareSymbols,w.emitAxioms
 w.analyze=func(component any,p *silver.Program)bool{
  switch x:=component.(type){case *DefaultPredicateAndWandSnapFunctionsContributor:return x==b.paw&&p==e.program&&sourcePaWAnalyze(x,p,e.blocks);case *MaskHeapFunctionsContributor:return x==b.heap&&sourceMaskPreambleAnalyze(x,p,b.mask)}
  return analyze(component,p)
 }
 w.declareSorts=func(component any,sink ProverLike)bool{
  switch x:=component.(type){case *DefaultPredicateAndWandSnapFunctionsContributor:s,k:=sink.(*DefaultAllProversT);return k&&x==b.paw&&sourcePaWDeclareSorts(x,s,e);case *MaskHeapFunctionsContributor:s,k:=sink.(*DefaultAllProversT);return k&&x==b.heap&&sourceMaskPreambleDeclareSorts(x,s,b.mask)}
  return declareSorts(component,sink)
 }
 w.sortsAfterAnalysis=func(component any)(sourceMainSortIterable,bool){
  switch x:=component.(type){case *DefaultPredicateAndWandSnapFunctionsContributor:if x!=b.paw||!sourceQPPreambleKnown(x,x.sourceQP){return sourceMainSortIterable{},false};return sourceMainSortIterable{builtin:x.sourceQP.sorts},true
  case *MaskHeapFunctionsContributor:if x!=b.heap{return sourceMainSortIterable{},false};sorts,k:=sourceMaskPreambleSorts(x,b.mask);return sourceMainSortIterable{builtin:sorts},k}
  return sortsAfterAnalysis(component)
 }
 w.declareSymbols=func(component any,sink ProverLike)bool{
  switch x:=component.(type){case *DefaultPredicateAndWandSnapFunctionsContributor:s,k:=sink.(*DefaultAllProversT);return k&&x==b.paw&&sourcePaWEmitBlocks(x,s,e,false);case *MaskHeapFunctionsContributor:s,k:=sink.(*DefaultAllProversT);return k&&x==b.heap&&sourceMaskPreambleEmit(x,s,b.mask,false)}
  return declareSymbols(component,sink)
 }
 w.emitAxioms=func(component any,sink ProverLike)bool{
  switch x:=component.(type){case *DefaultPredicateAndWandSnapFunctionsContributor:s,k:=sink.(*DefaultAllProversT);return k&&x==b.paw&&sourcePaWEmitBlocks(x,s,e,true);case *MaskHeapFunctionsContributor:s,k:=sink.(*DefaultAllProversT);return k&&x==b.heap&&sourceMaskPreambleEmit(x,s,b.mask,true)}
  return emitAxioms(component,sink)
 }
 w.qpBinding=b;return true
}
