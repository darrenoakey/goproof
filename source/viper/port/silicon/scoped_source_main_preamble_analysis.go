// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultMainVerifier.scala 581–622, selected actual receiver families.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceMainPreambleAnalysisEffects struct{
 self *sourceMainPreambleAnalysisEffects;verifier DefaultMainVerifier
 orders *sourceMainPreambleOrders;wrappers *sourceSortWrapperEmitEffects;concreteBinding *sourceMainPreambleConcreteBinding;functionsBinding *sourceMainFunctionsPreambleBinding;builtinBinding *sourceMainBuiltinPreambleBinding;userBinding *sourceMainUserDomainPreambleBinding;fvfBinding *sourceMainFVFPreambleBinding;qpBinding *sourceMainPaWMaskBinding
 analyze func(any,*silver.Program)bool
 predicateSupporter func(DefaultMainVerifier)(PredicateVerificationUnit,bool)
 predicateData func(PredicateVerificationUnit)(scala21318treeseqmap.SourceValueTreeSeqMap,bool)
 functionsSupporter func(DefaultMainVerifier)(FunctionsSupporter,bool)
 functionData func(FunctionsSupporter)(scala21318treeseqmap.SourceValueTreeSeqMap,bool)
 setPredicateData func(FunctionsSupporter,scala21318treeseqmap.SourceValueTreeSeqMap)bool
 declareSorts func(any,ProverLike)bool
 sortsAfterAnalysis func(any)(sourceMainSortIterable,bool) // actual retained receiver, no projection
 symbolConverter func(DefaultMainVerifier)(*DefaultSymbolConverterImpl,*sourceSymbolSortFactory,bool)
 declareSymbols func(any,ProverLike)bool
 domainsContributor func(DefaultMainVerifier)(*DefaultDomainsContributor,bool)
 emitUniqueness func(*DefaultDomainsContributor,ProverLike)bool
 emitAxioms func(any,ProverLike)bool
}
func(w *sourceMainPreambleAnalysisEffects)known(v DefaultMainVerifier)bool{return w!=nil&&w.self==w&&w.verifier==v&&sourceMainPreambleOrdersKnown(w.orders,v)&&w.wrappers.known(v)&&w.analyze!=nil&&w.predicateSupporter!=nil&&w.predicateData!=nil&&w.functionsSupporter!=nil&&w.functionData!=nil&&w.setPredicateData!=nil&&w.declareSorts!=nil&&w.sortsAfterAnalysis!=nil&&w.symbolConverter!=nil&&w.declareSymbols!=nil&&w.domainsContributor!=nil&&w.emitUniqueness!=nil&&w.emitAxioms!=nil}
type sourceMainPreambleDataPair struct{functionData scala21318treeseqmap.SourceValueTreeSeqMap;predicateData scala21318treeseqmap.SourceValueTreeSeqMap}
func sourceMainAnalyzePreamble(v DefaultMainVerifier,program *silver.Program,sink AllProvers,w *sourceMainPreambleAnalysisEffects)(*sourceMainPreambleDataPair,bool){
 if !w.known(v)||sink==nil{return nil,false};if _,k:=silver.ScopedSourceProgramFieldsOf(program);!k{return nil,false}
 if !sourcewriterlist.Forall(w.orders.analysis,func(c any)bool{return w.analyze(c,program)}){return nil,false}
 pred,k:=w.predicateSupporter(v);if !k||pred==nil{return nil,false};pd,k:=w.predicateData(pred);if !k||!pd.Known(){return nil,false}
 functions,k:=w.functionsSupporter(v);if !k||functions==nil{return nil,false};fd,k:=w.functionData(functions);if !k||!fd.Known(){return nil,false}
 functions,k=w.functionsSupporter(v);if !k||functions==nil||!w.setPredicateData(functions,pd){return nil,false}
 comment:=func(text string)bool{return sourceAllProversComment(sink,func()(string,bool){return text,true},w.wrappers.preamble.comments)}
 if !comment("////////// Sorts")||!sourcewriterlist.Forall(w.orders.sorts,func(c any)bool{return w.declareSorts(c,sink)}){return nil,false}
 if !comment("////////// Sort wrappers"){return nil,false}
 i,k:=sourceAtomicSort("Int",w.wrappers.sortModules);if !k{return nil,false};b,k:=sourceAtomicSort("Bool",w.wrappers.sortModules);if !k{return nil,false};r,k:=sourceAtomicSort("Ref",w.wrappers.sortModules);if !k{return nil,false};p,k:=sourceAtomicSort("Perm",w.wrappers.sortModules);if !k{return nil,false}
 sorts:=sourcewriterlist.Literal[Sort](i,b,r,p);if !sourceEmitSortWrappers(v,sorts,sink,w.wrappers){return nil,false}
 if !sourcewriterlist.Forall(w.orders.wrappers,func(c any)bool{ss,k:=w.sortsAfterAnalysis(c);return k&&sourceMainEmitSortIterable(v,ss,sink,w.wrappers)}){return nil,false}
 if !sourceMainEmitBackendWrappers(v,program,sink,w.wrappers,w.symbolConverter){return nil,false}
 if !comment("////////// Symbols")||!sourcewriterlist.Forall(w.orders.symbols,func(c any)bool{return w.declareSymbols(c,sink)}){return nil,false}
 if !comment("////////// Uniqueness assumptions from domains"){return nil,false};domains,k:=w.domainsContributor(v);if !k||domains==nil||!w.emitUniqueness(domains,sink){return nil,false}
 if !comment("////////// Axioms")||!sourcewriterlist.Forall(w.orders.axioms,func(c any)bool{return w.emitAxioms(c,sink)}){return nil,false}
 return &sourceMainPreambleDataPair{functionData:fd,predicateData:pd},true
}
