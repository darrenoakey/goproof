// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Main.verifyMember hook and function/predicate verification
// strict List phases. Actual supporter verification/effect authorities
// remain mandatory; exceptional Throwable catch/report path not admitted.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/logging";"gobra-direct/viper/silver")
type sourceMainMemberVerificationEffects struct{
 self *sourceMainMemberVerificationEffects
 main *DefaultMainVerifierImpl
 initial *sourceMainInitialStateEffects
 currentMillis func()(int64,bool)
 verifyFunction func(*DefaultFunctionsSupporterT,*State,*silver.Function)(sourcewriterlist.List[VerificationResult],bool)
 selectedFunction *sourceFunctionVerifyWitness
 verifyPredicate func(*PredicateSupporterObjT,*State,*silver.Predicate)(sourcewriterlist.List[VerificationResult],bool)
 selectedPredicate *sourcePredicateVerifyAbstractWitness
 resultModule func()(*silver.ScopedSourceEntityResultDemand,bool)
 report func(silver.Reporter,silver.VerificationResultMessage)bool
 logger func(*DefaultMainVerifierImpl)(*logging.Logger,bool)
 debug func(*logging.Logger,func()(string,bool))bool
 millisReadable func(int64)(string,bool)
 resultString func(silver.VerificationResult)(string,bool)
}
func(w *sourceMainMemberVerificationEffects)known(m *DefaultMainVerifierImpl,p *silver.Program)bool{
 return w!=nil&&w.self==w&&w.main==m&&w.initial.known(m,p)&&w.currentMillis!=nil&&((w.verifyFunction!=nil&&w.selectedFunction==nil)||(w.verifyFunction==nil&&w.selectedFunction!=nil&&w.selectedFunction.supporter==m.sourceMain.functions&&w.selectedFunction.selected!=nil&&w.selectedFunction.known(m.sourceMain.functions)))&&((w.verifyPredicate!=nil&&w.selectedPredicate==nil)||(w.verifyPredicate==nil&&w.selectedPredicate!=nil&&w.selectedPredicate.known(m.sourceMain.predicate)))&&w.resultModule!=nil&&w.report!=nil&&w.logger!=nil&&w.debug!=nil&&w.millisReadable!=nil&&w.resultString!=nil
}
// Exact concrete Main (not dependency-analysis-aware subclass) original
// verifyMember invokes the supplied function, passing unchanged v/member.
func sourceMainVerifyMemberSelected[M silver.Member](m *DefaultMainVerifierImpl,member M,f func(*DefaultMainVerifierImpl,M)(sourcewriterlist.List[VerificationResult],bool))(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if m==nil||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase)||!silver.ScopedSourceSiliconInitialStateMemberKnown(member)||f==nil{return no,false}
 return f(m,member)
}
func sourceMainReportMember(m *DefaultMainVerifierImpl,scope silver.Member,kind string,elapsed int64,results sourcewriterlist.List[VerificationResult],w *sourceMainMemberVerificationEffects)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 // Original report receiver, message companion, then result condensation.
 r:=m.Reporter();if !m.sourceMain.w.reporterKnown(r){return no,false}
 module,k:=w.resultModule();if !k||module==nil{return no,false}
 result,k:=sourceSiliconCondenseToViperResult(results);if !k{return no,false}
 msg,k:=silver.ScopedSourceEntityResultApply(module,"silicon",scope,elapsed,result);if !k||!w.report(r,msg){return no,false}
 // Scala LazyLogging debug by-name: do not demand name, duration or
 // second condense/String until the actual logger invokes the closure.
 logger,k:=w.logger(m);if !k||logger==nil{return no,false}
 if !w.debug(logger,func()(string,bool){
  name:=scope.Name();duration,k:=w.millisReadable(elapsed);if !k{return "",false}
  again,k:=sourceSiliconCondenseToViperResult(results);if !k{return "",false}
  text,k:=w.resultString(again);if !k{return "",false}
  return "Silicon finished verification of "+kind+" `"+name+"` in "+duration+" seconds with the following result: "+text,true
 }){return no,false}
 return sourceSiliconSetErrorScope(results,scope)
}
func sourceMainVerifyFunctions(m *DefaultMainVerifierImpl,p *silver.Program,data *sourceMainPreambleDataPair,w *sourceMainMemberVerificationEffects)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult];if !w.known(m,p){return no,false}
 // Strict units.toList (actual List already) before any member callback.
 supporter,k:=m.FunctionsSupporter().(*DefaultFunctionsSupporterT);if !k||supporter!=m.sourceMain.functions{return no,false}
 units,k:=sourceFunctionsSupporterUnits(supporter);if !k{return no,false}
 return sourcewriterlist.FlatMapListIteratorQualified(units,func(f *silver.Function)(sourcewriterlist.List[VerificationResult],bool){
  start,k:=w.currentMillis();if !k{return no,false}
  results,k:=sourceMainVerifyMemberSelected(m,f,func(v *DefaultMainVerifierImpl,member *silver.Function)(sourcewriterlist.List[VerificationResult],bool){
   receiver,k:=v.FunctionsSupporter().(*DefaultFunctionsSupporterT);if !k||receiver!=v.sourceMain.functions{return no,false}
   initial,k:=sourceMainCreateInitialState(m,member,p,data,w.initial);if !k{return no,false}
   var raw sourcewriterlist.List[VerificationResult];if w.selectedFunction!=nil{raw,k=sourceFunctionVerifySelected(receiver,initial,member,w.selectedFunction)}else{raw,k=w.verifyFunction(receiver,initial,member)};if !k{return no,false}
   return sourcewriterlist.FlatMapListIteratorQualified(raw,sourceSiliconExtractAllVerificationResults)
  });if !k{return no,false}
  end,k:=w.currentMillis();if !k{return no,false}
  return sourceMainReportMember(m,f,"function",end-start,results,w)
 })
}
func sourceMainVerifyPredicates(m *DefaultMainVerifierImpl,p *silver.Program,data *sourceMainPreambleDataPair,w *sourceMainMemberVerificationEffects)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult];if !w.known(m,p){return no,false}
 supporter,k:=m.PredicateSupporter().(*PredicateSupporterObjT);if !k||supporter!=m.sourceMain.predicate{return no,false}
 units,k:=sourcePredicateSupporterUnits(supporter);if !k{return no,false}
 return sourcewriterlist.FlatMapListIteratorQualified(units,func(pred *silver.Predicate)(sourcewriterlist.List[VerificationResult],bool){
  start,k:=w.currentMillis();if !k{return no,false}
  results,k:=sourceMainVerifyMemberSelected(m,pred,func(v *DefaultMainVerifierImpl,member *silver.Predicate)(sourcewriterlist.List[VerificationResult],bool){
   receiver,k:=v.PredicateSupporter().(*PredicateSupporterObjT);if !k||receiver!=v.sourceMain.predicate{return no,false}
   initial,k:=sourceMainCreateInitialState(m,member,p,data,w.initial);if !k{return no,false}
   var raw sourcewriterlist.List[VerificationResult];if w.selectedPredicate!=nil{raw,k=sourcePredicateVerifyAbstract(receiver,initial,member,w.selectedPredicate)}else{raw,k=w.verifyPredicate(receiver,initial,member)};if !k{return no,false}
   return sourcewriterlist.FlatMapListIteratorQualified(raw,sourceSiliconExtractAllVerificationResults)
  });if !k{return no,false}
  end,k:=w.currentMillis();if !k{return no,false}
  return sourceMainReportMember(m,pred,"predicate",end-start,results,w)
 })
}
