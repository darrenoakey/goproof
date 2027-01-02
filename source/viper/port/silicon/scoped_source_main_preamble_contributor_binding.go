// Selected concrete original preamble contributor receiver dispatch.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceMainPreambleConcreteBinding struct{self *sourceMainPreambleConcreteBinding;effects *sourceMainPreambleAnalysisEffects}
func sourceMainBindConcretePreambleContributors(v DefaultMainVerifier,w *sourceMainPreambleAnalysisEffects,b *sourceMainPreambleConcreteBinding)bool{
 if w==nil||w.self!=w||w.verifier!=v||v==nil||w.wrappers==nil||!w.wrappers.known(v)||b==nil||b.self!=b||b.effects!=w||w.concreteBinding!=nil||w.analyze==nil||w.declareSorts==nil||w.sortsAfterAnalysis==nil||w.declareSymbols==nil||w.emitAxioms==nil||w.predicateData!=nil{return false}
 analyze:=w.analyze;declareSorts:=w.declareSorts;sortsAfterAnalysis:=w.sortsAfterAnalysis;declareSymbols:=w.declareSymbols;emitAxioms:=w.emitAxioms
 w.analyze=func(component any,program *silver.Program)bool{
  switch c:=component.(type){
  case *MagicWandSnapFunctionsContributor:return sourceMagicWandPreambleAnalyze(c,program)
  case *PredicateSupporterObjT:return sourcePredicateSupporterAnalyze(c,program)
  default:return analyze(component,program)
  }
 }
 w.declareSorts=func(component any,sink ProverLike)bool{
  switch c:=component.(type){
  case *MagicWandSnapFunctionsContributor:s,k:=sink.(AllProvers);return k&&sourceMagicWandPreambleDeclareSorts(c,s,w.wrappers)
  case *PredicateSupporterObjT:return sourcePredicateSupporterKnown(c) // actual no-op
  default:return declareSorts(component,sink)
  }
 }
 w.sortsAfterAnalysis=func(component any)(sourceMainSortIterable,bool){
  switch c:=component.(type){
  case *MagicWandSnapFunctionsContributor:return sourceMagicWandPreambleSorts(c)
  case *PredicateSupporterObjT:if !sourcePredicateSupporterKnown(c){return sourceMainSortIterable{},false};return sourceMainSortIterable{list:c.sourcePredicateSupporter.sortsAfterAnalysis},true
  default:return sortsAfterAnalysis(component)
  }
 }
 w.declareSymbols=func(component any,sink ProverLike)bool{
  switch c:=component.(type){
  case *MagicWandSnapFunctionsContributor:s,k:=sink.(AllProvers);return k&&sourceMagicWandPreambleDeclareSymbols(c,s,w.wrappers.preamble)
  case *PredicateSupporterObjT:s,k:=sink.(AllProvers);return k&&sourcePredicateSupporterDeclareSymbols(c,s,w.wrappers)
  default:return declareSymbols(component,sink)
  }
 }
 w.emitAxioms=func(component any,sink ProverLike)bool{
  switch c:=component.(type){
  case *MagicWandSnapFunctionsContributor:return sourceMagicWandPreambleKnown(c) // actual no-op
  case *PredicateSupporterObjT:return sourcePredicateSupporterKnown(c) // actual no-op
  default:return emitAxioms(component,sink)
  }
 }
 w.predicateData=func(p PredicateVerificationUnit)(scala21318treeseqmap.SourceValueTreeSeqMap,bool){x,k:=p.(*PredicateSupporterObjT);if !k{return scala21318treeseqmap.SourceValueTreeSeqMap{},false};return sourcePredicateSupporterData(x)}
 w.concreteBinding=b;return true
}
