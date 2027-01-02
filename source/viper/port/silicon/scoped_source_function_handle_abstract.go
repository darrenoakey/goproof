// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionVerificationUnit.scala189–218 and emitAndRecordFunctionAxioms.
// Original selected abstract function with empty actual List contracts.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")

func sourceFunctionEmitAxiomEmpty(x *DefaultFunctionsSupporterT,args sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],w *sourceFunctionAxiomEmitWitness)bool{
 if !w.known(x)||!args.Known()||!args.IsEmpty(){return false}
 p,ops,k:=sourceFunctionVerifyProver(x);if !k||!w.terms.module(){return false}
 // Original Nil.map returns canonical Nil without invoking callback.
 terms,k:=sourcewriterlist.MapQualified(args,func(a *sourceFunctionsSupporterAxiomPair)(Term,bool){return a.term,sourceFunctionAxiomPairKnown(a)});if !k{return false}
 out,k:=sourceBuiltinOrderedFromActualIterator(w.terms,func()(func()(bool,bool),func()(Term,bool),bool){it,k:=sourcewriterlist.NewSourceListIterator(terms);if !k{return nil,nil,false};return it.HasNext,it.Next,true});if !k||p.sourceStdIO.debug{return false}
 if !out.foreach(func(t Term)bool{return sourceZ3ProverAssume(p,t,ops)}){return false}
 // Vector.appendedAll observes actual Nil.knownSize == 0 and retains
 // original receiver; no new Vector or additional iterator.
 before:=x.sourceFunctionsSupporter.emitted;if !before.Known(){return false}
 x.sourceFunctionsSupporter.emitted=before;return true
}
type sourceFunctionHandleAbstractWitness struct{
 self *sourceFunctionHandleAbstractWitness
 wrapper *sourceFunctionVerifyWitness
 state *sourceFunctionStateCopyWitness
 spec *sourceFunctionSpecVerificationWitness
 symbols *sourceRecorderMergeSymbolWitness
 emit *sourceFunctionAxiomEmitWitness
 body *sourceFunctionHandleBodyWitness
 postAxiom *sourceFunctionPostAxiomWitness
 postPropagation *sourceFunctionPostPropagationWitness
}
func(w *sourceFunctionHandleAbstractWitness)known(x *DefaultFunctionsSupporterT)bool{return w!=nil&&w.self==w&&w.wrapper.known(x)&&w.state.known()&&w.spec.known(x)&&w.spec.wrapper==w.wrapper&&w.symbols.known()&&w.symbols.factories==w.wrapper.factories&&w.emit.known(x)&&w.emit.wrapper==w.wrapper}
func sourceFunctionHandleAbstract(x *DefaultFunctionsSupporterT,sInit *State,f *silver.Function,w *sourceFunctionHandleAbstractWitness)(VerificationResult,bool){
 if !w.known(x)||!sourceInitialStateKnown(sInit){return nil,false}
 data,k:=sourceFunctionVerifyData(x,f,w.wrapper);if !k{return nil,false}
 s,k:=sourceFunctionInitialStateCopy(sInit,data,w.state);if !k{return nil,false}
 pending,k:=sourceFunctionSpecBeforeAdvance(x,s,f,w.spec);if !k{return nil,false}
 pair,k:=sourceFunctionSpecComplete(pending,w.symbols);if !k||!sourceFunctionDataPhaseOneKnown(data){return nil,false}
 result1:=pair.result;if _,k=sourceSiliconResultFields(result1);!k{return nil,false}
 a:=data.sourceFunctionPrefix.axioms
 if fatal,isFatal:=result1.(FatalResult);isFatal{
  before:=a.verificationFailures
  a.verificationFailures,k=sourcewritervec.AppendOne(before,fatal);if !k{return nil,false}
  return result1,true
 }
 // Actual eager tuple fields, same identities supplied as singleton
 // reference varargs in separate original emit calls.
 if !sourceFunctionEmitAxiomOne(x,a.limitedWithInfo,w.emit){return nil,false}
 if !sourceFunctionEmitAxiomOne(x,a.triggerWithInfo,w.emit){return nil,false}
 encoding:=x.sourceFunctionsSupporter.encoding
 decls,k:=sourceDefaultFunctionDeclsAfterWellDefinedness(encoding,data);if !k||!decls.IsEmpty(){return nil,false}
 // Original eta-expanded decider.prover.declare receiver captured
 // independently before the complete empty List.map.
 prover,ops,k:=sourceFunctionVerifyProver(x);if !k{return nil,false}
 if _,k=sourcewriterlist.MapQualified(decls,func(d Decl)(struct{},bool){return struct{}{},sourceZ3ProverDeclare(prover,d,ops)});!k{return nil,false}
 auxiliary,k:=sourceDefaultFunctionAuxiliaryAxioms(encoding,data);if !k||!auxiliary.IsEmpty(){return nil,false}
 pairs,k:=sourcewriterlist.MapQualified(auxiliary,func(t Term)(*sourceFunctionsSupporterAxiomPair,bool){return &sourceFunctionsSupporterAxiomPair{term:t,info:data.sourceFunctionPrefix.metadata.auxiliary},true});if !k||!sourceFunctionEmitAxiomEmpty(x,pairs,w.emit){return nil,false}
 seqModule:=x.sourceFunctionsSupporter.witness.seqModule
 if w.postAxiom!=nil{
  if w.postPropagation==nil||w.postPropagation.post!=w.postAxiom{return nil,false}
  posts,k:=sourceFunctionDataPostAxiom(data,w.postAxiom);if !k||!sourceFunctionEmitAxiomList(x,posts,w.emit){return nil,false}
  propagation,k:=sourceFunctionDataPostPropagation(data,w.postPropagation);if !k||!sourceFunctionEmitAxiomList(x,propagation,w.emit){return nil,false}
  // Original captured this.postConditionAxiomsWithInfo before second
  // independent postAxiomWithInfo Lazy and actual Vector ++ List.
  before:=x.sourceFunctionsSupporter.post
  again,k:=sourceFunctionDataPostAxiom(data,w.postAxiom);if !k{return nil,false}
  after,k:=sourceFunctionAppendPostVector(before,again,x.sourceFunctionsSupporter.witness.vectorModule);if !k{return nil,false}
  x.sourceFunctionsSupporter.post=after
 }else{
  if w.postPropagation!=nil{return nil,false}
  posts,k:=sourceFunctionDataEmptyPostAxiom(data,false,seqModule,x.sourceFunctionsSupporter.witness.seqVarargs);if !k||!sourceFunctionEmitAxiomEmpty(x,posts,w.emit){return nil,false}
  propagation,k:=sourceFunctionDataEmptyPostAxiom(data,true,seqModule,x.sourceFunctionsSupporter.witness.seqVarargs);if !k||!sourceFunctionEmitAxiomEmpty(x,propagation,w.emit){return nil,false}
  beforePost:=x.sourceFunctionsSupporter.post
  again,k:=sourceFunctionDataEmptyPostAxiom(data,false,seqModule,x.sourceFunctionsSupporter.witness.seqVarargs);if !k||!again.IsEmpty()||!beforePost.Known(){return nil,false}
  x.sourceFunctionsSupporter.post=beforePost
 }
 body,k:=silver.ScopedSourceSiliconFunctionBody(f);if !k{return nil,false}
 if body.IsEmpty(){return result1,true}
 if w.body==nil{return nil,false}
 return sourceFunctionHandleBody(x,f,data,result1,pair.phase1,w,w.body)
}
