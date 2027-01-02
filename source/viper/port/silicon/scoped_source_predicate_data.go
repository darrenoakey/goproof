// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourcePredicateDataOwner struct{
 self *PredicateData;predicate *silver.Predicate;converter *DefaultSymbolConverterImpl;factory *sourceSymbolSortFactory
 predContents sourceoption.Option[PredicateContentsTree]
 params sourceoption.Option[sourcewriterlist.List[*Var]]
 argumentSorts sourcewriterlist.List[Sort];argumentVector sourcewritervec.SourceWriterEffectVector[Sort]
 triggerFunction *Fun
 verified *sourceRecorderHandlerMergePending
}
func sourceNewPredicateData(predicate *silver.Predicate,c *DefaultSymbolConverterImpl,triggerSort Sort,recorder *sourceRecorderHandlerEmptyWitness,factory *sourceSymbolSortFactory,ids *sourceIdentifierModuleWitness,functions *sourceSelectedFactoryWitness,modules *sourceAtomicSortModuleWitness)(*PredicateData,bool){
 if predicate==nil||!factory.known(c)||!sourceSortKnown(triggerSort)||!recorder.known()||!ids.known()||!functions.known(){return nil,false}
 x:=&PredicateData{predicate:predicate,symbolConvert:c};if !sourceInitFunctionRecorderHandler(&x.FunctionRecorderHandlerBase,x,recorder){return nil,false}
 o:=&sourcePredicateDataOwner{self:x,predicate:predicate,converter:c,factory:factory}
 o.predContents=sourceoption.None[PredicateContentsTree]();o.params=sourceoption.None[sourcewriterlist.List[*Var]]()
 args,k:=silver.ScopedSourceSiliconPredicateSnapMapFormals(predicate,func(fm *silver.LocalVarDecl)(Sort,bool){return sourceSymbolConverterToSort(c,fm.Typ(),factory)});if !k{return nil,false}
 o.argumentSorts,k=silver.ScopedSourceSiliconDomainSeqList(args);if !k{o.argumentVector,k=silver.ScopedSourceSiliconDomainSeqVector(args);if !k||o.argumentVector.Len()>32{return nil,false}}
 // Original Fun module before Identifier module/name and fresh identifier,
 // then actual triggerSort +: argumentSorts, then Bool module.
 if !sourceSelectedFactoryModule(FunObj,functions){return nil,false}
 idModule,k:=sourceIdentifierModule(ids);if !k{return nil,false};name,k:=silver.ScopedSourceSiliconPredicateSnapName(predicate);if !k{return nil,false}
 id,k:=sourceIdentifierApply(idModule,name+"%trigger",ids);if !k{return nil,false}
 var allArgs sourcewriterlist.List[Sort];var allVector sourcewritervec.SourceWriterEffectVector[Sort]
 if o.argumentSorts.Known(){allArgs=sourcewriterlist.Cons(triggerSort,o.argumentSorts)}else{allVector,k=sourcewritervec.PrependOne(o.argumentVector,triggerSort);if !k{return nil,false}}
 result,k:=sourceAtomicSort("Bool",modules);if !k{return nil,false}
 var trig *Fun
 if allArgs.Known(){trig,k=sourceFunApply(FunObj,id,allArgs,result,functions)}else{trig,k=sourceFunApplyVector(FunObj,id,allVector,result,functions)};if !k{return nil,false}
 o.triggerFunction=trig;x.triggerFunction=trig;x.sourcePredicateData=o;return x,sourcePredicateDataKnown(x)
}
func sourcePredicateDataKnown(x *PredicateData)bool{
 if x==nil||x.sourcePredicateData==nil{return false};o:=x.sourcePredicateData
 return o.self==x&&o.predicate==x.predicate&&o.converter==x.symbolConvert&&o.factory.known(o.converter)&&sourceRecorderHandlerInitiallyKnown(&x.FunctionRecorderHandlerBase,x)&&o.predContents.IsEmpty()&&o.params.IsEmpty()&&sourcePredicateDataArgsKnown(o)&&x.argumentSorts==nil&&o.triggerFunction==x.triggerFunction&&sourceFunKnown(o.triggerFunction)
}
func(x *PredicateData)requireOrdinaryPredicateData(){if x.sourcePredicateData!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source PredicateData native entry held"})}}
func sourcePredicateDataArgumentSorts(x *PredicateData)(sourcewriterlist.List[Sort],bool){if !sourcePredicateDataKnown(x)||!x.sourcePredicateData.argumentSorts.Known(){return sourcewriterlist.List[Sort]{},false};return x.sourcePredicateData.argumentSorts,true}
func sourcePredicateDataArgsKnown(o *sourcePredicateDataOwner)bool{
 if o==nil||o.argumentSorts.Known()==o.argumentVector.Known(){return false}
 if o.argumentSorts.Known(){return sourcewriterlist.Forall(o.argumentSorts,sourceSortKnown)}
 if o.argumentVector.Len()>32{return false};for i:=0;i<o.argumentVector.Len();i++{if !sourceSortKnown(o.argumentVector.At(i)){return false}};return true
}
func sourcePredicateDataArgumentVector(x *PredicateData)(sourcewritervec.SourceWriterEffectVector[Sort],bool){
 if !sourcePredicateDataKnown(x)||!x.sourcePredicateData.argumentVector.Known(){return sourcewritervec.SourceWriterEffectVector[Sort]{},false};return x.sourcePredicateData.argumentVector,true
}
