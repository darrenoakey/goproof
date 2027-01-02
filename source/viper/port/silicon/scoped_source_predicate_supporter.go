// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourcePredicateSupporterWitness struct{
 self *sourcePredicateSupporterWitness;verifier Verifier
 packageModule,mapModule func()bool
 keyOccurrence func(*silver.Predicate,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
 converter func(Verifier)(*DefaultSymbolConverterImpl,*sourceSymbolSortFactory,bool)
 heapSupporter func(Verifier)(HeapSupportRules,bool)
 predicateTriggerSort func(HeapSupportRules)(Sort,bool)
 recorder *sourceRecorderHandlerEmptyWitness
 ids *sourceIdentifierModuleWitness
 factories *sourceSelectedFactoryWitness
 modules *sourceAtomicSortModuleWitness
}
func(w *sourcePredicateSupporterWitness)known(v Verifier)bool{return w!=nil&&w.self==w&&w.verifier==v&&v!=nil&&w.packageModule!=nil&&w.mapModule!=nil&&w.keyOccurrence!=nil&&w.converter!=nil&&w.heapSupporter!=nil&&w.predicateTriggerSort!=nil&&w.recorder.known()&&w.ids.known()&&w.factories.known()&&w.modules!=nil}
type sourcePredicateSupporterOwner struct{
 self *PredicateSupporterObjT;witness *sourcePredicateSupporterWitness
 predicateData scala21318treeseqmap.SourceValueTreeSeqMap
 sortsAfterAnalysis,sortsAfterVerification sourcewriterlist.List[Sort]
 axiomsAfterAnalysis,axiomsAfterVerification sourcewriterlist.List[Term]
 symbolsAfterVerification sourcewriterlist.List[Decl]
}
type sourcePredicateSupporterSymbolEither struct{left bool;comment string;right Decl}
func sourcePredicateSupporterInitialSymbols(data scala21318treeseqmap.SourceValueTreeSeqMap)(sourcewriterlist.List[Decl],bool){
 // Original Map.values.flatMap View.FlatMap knownSize0 delegates
 // immutable Iterable/List; callback unreachable for original empty map.
 size,k:=data.Size();if !k||size!=0{return sourcewriterlist.List[Decl]{},false}
 fresh:=sourcewriterlist.Nil[Decl]()
 partition,k:=sourcewriterlist.PartitionQualified(fresh,func(d Decl)(bool,bool){_,yes:=d.(*MacroDecl);return yes,true});if !k{return sourcewriterlist.List[Decl]{},false}
 macros,other,k:=sourcewriterlist.PartitionPairLists[Decl](partition);if !k{return sourcewriterlist.List[Decl]{},false}
 initial:=sourcewriterlist.Literal(&sourcePredicateSupporterSymbolEither{left:true,comment:"Declaring symbols related to program functions (from verification)"})
 others,k:=sourcewriterlist.MapQualified(other,func(d Decl)(*sourcePredicateSupporterSymbolEither,bool){return &sourcePredicateSupporterSymbolEither{right:d},true});if !k{return sourcewriterlist.List[Decl]{},false}
 first:=sourcewriterlist.Concat(initial,others)
 last,k:=sourcewriterlist.MapQualified(macros,func(d Decl)(*sourcePredicateSupporterSymbolEither,bool){return &sourcePredicateSupporterSymbolEither{right:d},true});if !k{return sourcewriterlist.List[Decl]{},false}
 all:=sourcewriterlist.Concat(first,last)
 return sourcewriterlist.CollectQualified(all,func(e *sourcePredicateSupporterSymbolEither)(Decl,bool,bool){if e==nil{return nil,false,false};if e.left{return nil,false,true};return e.right,true,e.right!=nil})
}
func sourceNewPredicateSupporter(v Verifier,w *sourcePredicateSupporterWitness)(*PredicateSupporterObjT,bool){
 if !w.known(v){return nil,false};x:=&PredicateSupporterObjT{verifier:v};x.InitSelf(x);o:=&sourcePredicateSupporterOwner{self:x,witness:w}
 if !w.mapModule(){return nil,false};o.predicateData=scala21318treeseqmap.EmptySourceValueTreeSeqMap()
 o.sortsAfterAnalysis=sourcewriterlist.Nil[Sort]();o.axiomsAfterAnalysis=sourcewriterlist.Nil[Term]();o.sortsAfterVerification=sourcewriterlist.Nil[Sort]()
 var k bool;o.symbolsAfterVerification,k=sourcePredicateSupporterInitialSymbols(o.predicateData);if !k{return nil,false}
 o.axiomsAfterVerification=sourcewriterlist.Nil[Term]();x.sourcePredicateSupporter=o;return x,sourcePredicateSupporterKnown(x)
}
func sourcePredicateSupporterKnown(x *PredicateSupporterObjT)bool{
 if x==nil||x.Self()!=x||x.sourcePredicateSupporter==nil{return false};o:=x.sourcePredicateSupporter
 return o.self==x&&o.witness.known(x.verifier)&&o.predicateData.Known()&&o.sortsAfterAnalysis.Known()&&o.sortsAfterAnalysis.IsEmpty()&&o.axiomsAfterAnalysis.Known()&&o.axiomsAfterAnalysis.IsEmpty()&&o.sortsAfterVerification.Known()&&o.sortsAfterVerification.IsEmpty()&&o.symbolsAfterVerification.Known()&&o.symbolsAfterVerification.IsEmpty()&&o.axiomsAfterVerification.Known()&&o.axiomsAfterVerification.IsEmpty()
}
func(x *PredicateSupporterObjT)requireOrdinaryPredicateSupporter(){if x.sourcePredicateSupporter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source PredicateSupporter native entry held"})}}
func sourcePredicateSupporterAnalyze(x *PredicateSupporterObjT,program *silver.Program)bool{
 if !sourcePredicateSupporterKnown(x){return false};w:=x.sourcePredicateSupporter.witness
 // Original package toMap receiver before evaluation of strict predicates.map.
 if !w.packageModule(){return false};fields,k:=silver.ScopedSourceProgramFieldsOf(program);if !k{return false}
 pairs,k:=sourcewriterlist.MapQualified(fields.Predicates,func(pred *silver.Predicate)(*scala21318treeseqmap.SourceValueTreeSeqPair,bool){
  name,k:=silver.ScopedSourceSiliconPredicateSnapName(pred);if !k{return nil,false};key,k:=w.keyOccurrence(pred,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
  c,f,k:=w.converter(x.verifier);if !k||c==nil{return nil,false};heap,k:=w.heapSupporter(x.verifier);if !k||heap==nil{return nil,false};trigger,k:=w.predicateTriggerSort(heap);if !k{return nil,false}
  data,k:=sourceNewPredicateData(pred,c,trigger,w.recorder,f,w.ids,w.factories,w.modules);if !k{return nil,false}
  return scala21318treeseqmap.NewSourceValueTreeSeqPair(key,data)
 });if !k||!w.mapModule(){return false}
 // Original package toMap uses TreeSeqMap.empty ++ completed List.
 empty:=scala21318treeseqmap.EmptySourceValueTreeSeqMap();result,k:=empty.ConcatPairs(pairs,func(a,b any)(bool,bool){x,k1:=a.(*PredicateData);y,k2:=b.(*PredicateData);if !k1||!k2||!sourcePredicateDataKnown(x)||!sourcePredicateDataKnown(y){return false,false};return x==y,true});if !k{return false}
 x.sourcePredicateSupporter.predicateData=result;return true
}
func sourcePredicateSupporterData(x *PredicateSupporterObjT)(scala21318treeseqmap.SourceValueTreeSeqMap,bool){
 if !sourcePredicateSupporterKnown(x){return scala21318treeseqmap.SourceValueTreeSeqMap{},false};return x.sourcePredicateSupporter.predicateData,true
}
func sourcePredicateSupporterUnits(x *PredicateSupporterObjT)(sourcewriterlist.List[*silver.Predicate],bool){
 data,k:=sourcePredicateSupporterData(x);if !k{return sourcewriterlist.List[*silver.Predicate]{},false}
 // Original actual generic immutable Iterable map then toSeq List identity.
 return scala21318treeseqmap.SourceValueTreeSeqMapValuesMap(data,func(v any)(*silver.Predicate,bool){d,k:=v.(*PredicateData);if !k||!sourcePredicateDataKnown(d){return nil,false};return d.Predicate(),true})
}
func sourcePredicateSupporterSymbols(x *PredicateSupporterObjT)(sourcewriterlist.List[*Fun],bool){
 data,k:=sourcePredicateSupporterData(x);if !k{return sourcewriterlist.List[*Fun]{},false}
 return scala21318treeseqmap.SourceValueTreeSeqMapValuesMap(data,func(v any)(*Fun,bool){d,k:=v.(*PredicateData);if !k||!sourcePredicateDataKnown(d){return nil,false};return d.TriggerFunction(),true})
}
func sourcePredicateSupporterDeclareSymbols(x *PredicateSupporterObjT,sink AllProvers,w *sourceSortWrapperEmitEffects)bool{
 if !sourcePredicateSupporterKnown(x){return false};if !sourceAllProversComment(sink,func()(string,bool){return "Declaring predicate trigger functions",true},w.preamble.comments){return false}
 symbols,k:=sourcePredicateSupporterSymbols(x);if !k{return false};return sourcewriterlist.Forall(symbols,func(f *Fun)bool{
  factory:=x.sourcePredicateSupporter.witness.factories;if !sourceSelectedFactoryModule(FunctionDeclObj,factory){return false};d,k:=sourceFunctionDeclApply(FunctionDeclObj,f,factory);return k&&sourceAllProversDeclare(sink,d,w)
 })
}
func sourcePredicateSupporterReset(x *PredicateSupporterObjT)bool{
 if !sourcePredicateSupporterKnown(x)||!x.sourcePredicateSupporter.witness.mapModule(){return false};x.sourcePredicateSupporter.predicateData=scala21318treeseqmap.EmptySourceValueTreeSeqMap();return true
}
