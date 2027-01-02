// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionVerificationUnit.scala325–357 and PredicateVerificationUnit
// selected actual post-verification generation (empty fresh declarations).
package silicon
import("gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")

type sourcePostVerificationSymbolsWitness struct{
 self *sourcePostVerificationSymbolsWitness
 main *DefaultMainVerifierImpl
 factories *sourceSelectedFactoryWitness
 decls *sourceBuiltinOrderedWitness[Decl]
 terms *sourceBuiltinOrderedWitness[Term]
 keys *sourceBuiltinKeyAuthority
 seqModule func()bool
 singletonEither func(*sourcePredicateSupporterSymbolEither)bool
 constModule func()bool
}
func(w *sourcePostVerificationSymbolsWitness)known(m *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.main==m&&w.factories.known()&&w.decls.known()&&w.terms.known()&&w.keys.known()&&w.keys.terms.factories==w.factories&&w.terms.keys==w.keys.axioms&&w.seqModule!=nil&&w.singletonEither!=nil&&w.constModule!=nil}
func sourcePostVerificationSymbolList(mapping scala21318treeseqmap.SourceValueTreeSeqMap,function bool,w *sourcePostVerificationSymbolsWitness)(sourcewriterlist.List[*sourcePredicateSupporterSymbolEither],bool){
 var no sourcewriterlist.List[*sourcePredicateSupporterSymbolEither]
 if !mapping.Known(){return no,false}
 // Original Map.values.flatMap actual callback opens actual ordered
 // declaration owner iterator. Positive map, empty selected sets.
 fresh,k:=scala21318treeseqmap.SourceValueTreeSeqMapValuesFlatMapIterator(mapping,func(raw any)(func()(bool,bool),func()(Decl,bool),bool){
  var o *sourceRecorderHandlerOwner;var known func(any)bool
  if function{
   d,k:=raw.(*FunctionData);if !k||!sourceFunctionDataPhaseOneKnown(d){return nil,nil,false}
   o=d.FunctionRecorderHandlerBase.sourceRecorderHandler
   known=d.sourceFunctionPrefix.axioms.firstAdvance.recorder.sourceActualRecorder.w.setKnown
  }else{
   d,k:=raw.(*PredicateData);if !k||!sourcePredicateDataVerifiedKnown(d){return nil,nil,false}
   o=d.FunctionRecorderHandlerBase.sourceRecorderHandler
   r:=d.sourcePredicateData.verified.noop.sourceNoop
   known=func(v any)bool{same,k:=r.w.empty.same(r.sets[0],v);return same&&k}
  }
  set,k:=sourceBuiltinOrderedRetainedEmpty(o.freshSymbolsAcrossAllPhases,w.decls,known);if !k{return nil,nil,false}
  it,k:=set.iterator();if !k{return nil,nil,false};return it.hasNext,it.next,true
 });if !k{return no,false}
 partition,k:=sourcewriterlist.PartitionQualified(fresh,func(d Decl)(bool,bool){_,yes:=d.(*MacroDecl);return yes,true});if !k{return no,false}
 macros,other,k:=sourcewriterlist.PartitionPairLists[Decl](partition);if !k{return no,false}
 if !w.seqModule(){return no,false}
 left:=&sourcePredicateSupporterSymbolEither{left:true,comment:"Declaring symbols related to program functions (from verification)"}
 if !w.singletonEither(left){return no,false}
 initial:=sourcewriterlist.Literal(left)
 others,k:=sourcewriterlist.MapQualified(other,func(d Decl)(*sourcePredicateSupporterSymbolEither,bool){return &sourcePredicateSupporterSymbolEither{right:d},true});if !k{return no,false}
 first:=sourcewriterlist.Concat(initial,others)
 last,k:=sourcewriterlist.MapQualified(macros,func(d Decl)(*sourcePredicateSupporterSymbolEither,bool){return &sourcePredicateSupporterSymbolEither{right:d},true});if !k{return no,false}
 return sourcewriterlist.Concat(first,last),true
}
func sourcePostVerificationDeclareSymbols(supporter any,sink *sourceAggregateOwner,w *sourcePostVerificationSymbolsWitness)bool{
 if sink==nil||!sourceAggregateBaseKnown(sink,sink.base)||!w.known(sink.main){return false}
 var mapping scala21318treeseqmap.SourceValueTreeSeqMap;function:=false
 switch actual:=supporter.(type){
 case *DefaultFunctionsSupporterT:if actual!=sink.main.sourceMain.functions||!sourceFunctionsSupporterKnown(actual){return false};mapping=actual.sourceFunctionsSupporter.functionData;function=true
 case *PredicateSupporterObjT:if actual!=sink.main.sourceMain.predicate||!sourcePredicateSupporterKnown(actual){return false};mapping=actual.sourcePredicateSupporter.predicateData
 default:return false
 }
 items,k:=sourcePostVerificationSymbolList(mapping,function,w);if !k{return false}
 if !sourcewriterlist.Forall(items,func(e *sourcePredicateSupporterSymbolEither)bool{if e==nil{return false};if e.left{return sourceAggregateComment(sink,func()(string,bool){return e.comment,true})};return e.right!=nil&&sourceAggregateDeclare(sink,e.right)}){return false}
 if !function{return true}
 // Original independent freshVars Vector foreach, actual ConstDecl
 // module before variable and FunctionDecl factory.
 vars:=supporter.(*DefaultFunctionsSupporterT).sourceFunctionsSupporter.freshVars
 // Actual Vector.foreach vectorSliceCount/foreachRec, selected
 // fitting Vector1 direct array traversal, Vector0 no slices.
 if !vars.Known()||vars.Len()>32{return false}
 for i:=0;i<vars.Len();i++{v:=vars.At(i);if !w.constModule()||!sourceVarKnown(v)||!sourceSelectedFactoryModule(FunctionDeclObj,w.factories){return false};d,k:=sourceFunctionDeclApply(FunctionDeclObj,v,w.factories);if !k||!sourceAggregateDeclare(sink,d){return false}}
 return true
}
func sourcePostVerificationEmitFunctionAxioms(x *DefaultFunctionsSupporterT,sink *sourceAggregateOwner,w *sourcePostVerificationSymbolsWitness)bool{
 if !sourceFunctionsSupporterKnown(x)||sink==nil||!sourceAggregateBaseKnown(sink,sink.base)||x!=sink.main.sourceMain.functions||!w.known(sink.main){return false}
 // Original sink receiver then IOS module, independent actual
 // emittedFunctionAxioms getter (Vector.map) before IOS.from.
 if !w.terms.module(){return false}
 pairs:=x.sourceFunctionsSupporter.emitted
 terms,k:=sourcewritervec.Map(pairs,func(p *sourceFunctionsSupporterAxiomPair)(Term,bool){return p.term,sourceFunctionAxiomPairKnown(p)});if !k{return false}
 set,k:=sourceBuiltinOrderedFromActualIterator(w.terms,func()(func()(bool,bool),func()(Term,bool),bool){it,k:=sourcewritervec.NewSourceFittingVectorIterator(terms);if !k{return nil,nil,false};return it.HasNext,it.Next,true});if !k||sink.debug{return false}
 return set.foreach(func(t Term)bool{return sourceAggregateAssume(sink,t)})
}
