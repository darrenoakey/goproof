// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// PredicateVerificationUnit.scala88–150 selected abstract predicate.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")

type sourcePredicateVerifyAbstractWitness struct{
 self *sourcePredicateVerifyAbstractWitness
 supporter *PredicateSupporterObjT
 args *sourcePredicateVerifyArgumentsWitness
 state *sourcePredicateStateWitness
 symbols *sourceRecorderMergeSymbolWitness
 logger func(*PredicateSupporterObjT)(*logging.Logger,bool)
 debug func(*logging.Logger,func()(string,bool))bool
 openLog func(*PredicateSupporterObjT,*silver.Predicate)bool
 closeLog func(*PredicateSupporterObjT)bool
 key func(*silver.Predicate,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
 errorModule,partialModule,partialClass func()bool
 applyPartial func(*silver.Predicate,silver.ErrorReason)(silver.VerificationError,bool)
 seqModule,emptyVarargs,successModule func()bool
 singletonVar func(*Var)bool
 singletonRecorder func(FunctionRecorder)bool
 singletonResult func(VerificationResult)bool
}
func(w *sourcePredicateVerifyAbstractWitness)known(x *PredicateSupporterObjT)bool{
 return w!=nil&&w.self==w&&w.supporter==x&&w.args.known(x)&&w.state.known()&&w.symbols.known()&&w.logger!=nil&&w.debug!=nil&&w.openLog!=nil&&w.closeLog!=nil&&w.key!=nil&&w.errorModule!=nil&&w.partialModule!=nil&&w.partialClass!=nil&&w.applyPartial!=nil&&w.seqModule!=nil&&w.emptyVarargs!=nil&&w.successModule!=nil&&w.singletonVar!=nil&&w.singletonRecorder!=nil&&w.singletonResult!=nil
}
func sourcePredicateVerifyData(x *PredicateSupporterObjT,predicate *silver.Predicate,w *sourcePredicateVerifyAbstractWitness)(*PredicateData,bool){
 if !w.known(x){return nil,false}
 mapping:=x.sourcePredicateSupporter.predicateData;name:=predicate.Name()
 key,k:=w.key(predicate,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
 raw,k:=mapping.Apply(key);if !k{return nil,false}
 d,k:=raw.(*PredicateData);if !k||d==nil||d.sourcePredicateData==nil||d.sourcePredicateData.self!=d||d.predicate!=predicate{return nil,false}
 return d,true
}
func sourcePredicateDataVerifiedKnown(d *PredicateData)bool{
 if d==nil||d.sourcePredicateData==nil{return false}
 o:=d.sourcePredicateData;p:=o.verified
 return o.self==d&&o.predicate==d.predicate&&o.converter==d.symbolConvert&&o.factory.known(o.converter)&&sourcePredicateDataArgsKnown(o)&&sourceFunKnown(o.triggerFunction)&&o.triggerFunction==d.triggerFunction&&o.predContents.Known()&&o.predContents.IsEmpty()&&o.params.Known()&&o.params.IsDefined()&&o.params.Get().Known()&&p!=nil&&p.self==p&&p.owner==d.FunctionRecorderHandlerBase.sourceRecorderHandler&&p.owner!=nil&&p.owner.base==&d.FunctionRecorderHandlerBase&&p.owner.mergeStarted&&p.symbolsComplete&&p.noop!=nil&&sourceNoopRecorderKnown(p.noop)
}
func sourcePredicateVerifyAbstract(x *PredicateSupporterObjT,sInit *State,predicate *silver.Predicate,w *sourcePredicateVerifyAbstractWitness)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if !w.known(x)||!sourceInitialStateKnown(sInit){return no,false}
 // Original logger receiver before independent by-name interpolation.
 logger,k:=w.logger(x);if !k||logger==nil||!w.debug(logger,func()(string,bool){return "\n\n---------- PREDICATE "+predicate.Name()+"----------\n",true}){return no,false}
 m:=x.verifier.(*DefaultMainVerifierImpl)
 d,k:=m.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return no,false}
 prover,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||prover!=d.sourceDecider.prover{return no,false}
 prover.Comment(func()string{return "---------- "+predicate.Name()+" ----------"})
 if !w.openLog(x,predicate){return no,false}
 args,k:=sourcePredicateVerifyArgumentValues(x,sInit,predicate,w.args);if !k{return no,false}
 state,k:=sourcePredicateVerifyState(args,w.state);if !k||!sourcePredicateStateKnown(state){return no,false}
 // Original partial error constructor even in absent body case,
 // then independent Seq() empty branchResults before body match.
 err,k:=silver.ScopedSourceNewPredicateNotWellformedPartial(predicate,w.errorModule,w.partialModule,w.partialClass,w.applyPartial);if !k||!silver.ScopedSourcePredicatePartialKnown(err){return no,false}
 if !w.seqModule()||!w.emptyVarargs(){return no,false}
 body,k:=silver.ScopedSourceSiliconPredicateSnapBody(predicate);if !k||!body.IsEmpty()||!w.successModule(){return no,false}
 result,k:=sourceNewSiliconSuccess();if !k{return no,false}
 // Original independent second body getter short-circuits fatal and
 // simplified guard, selected None overallResult.
 again,k:=silver.ScopedSourceSiliconPredicateSnapBody(predicate);if !k||!again.IsEmpty(){return no,false}
 overall:=sourceoption.None[PredicateContentsTree]()
 data,k:=sourcePredicateVerifyData(x,predicate,w);if !k||!sourcePredicateDataKnown(data){return no,false};data.sourcePredicateData.predContents=overall
 data2,k:=sourcePredicateVerifyData(x,predicate,w);if !k||data2!=data{return no,false}
 // Original setter receiver before Some(Seq(snap) ++ complete map).
 if !w.seqModule()||!w.singletonVar(args.snap){return no,false}
 first:=sourcewriterlist.Literal(args.snap)
 locals,k:=sourcewriterlist.MapQualified(args.pairs,func(pair *scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair])(*Var,bool){if pair==nil||pair.Value==nil{return nil,false};v,k:=pair.Value.term.(*Var);return v,k&&sourceVarKnown(v)});if !k{return no,false}
 data2.sourcePredicateData.params=sourceoption.Some(sourcewriterlist.Concat(first,locals))
 data3,k:=sourcePredicateVerifyData(x,predicate,w);if !k||data3!=data{return no,false}
 if !w.seqModule()||!w.singletonRecorder(args.recorder){return no,false}
 recorders:=sourcewriterlist.Literal[FunctionRecorder](args.recorder)
 if !w.seqModule()||!w.emptyVarargs(){return no,false}
 additional:=sourcewriterlist.Nil[Decl]()
 pending,k:=sourcePredicateNoopMergePrefix(data3,recorders);if !k||!sourceRecorderMergeSymbols(pending,additional,w.symbols){return no,false}
 data3.sourcePredicateData.verified=pending
 if !sourcePredicateDataVerifiedKnown(data3)||!w.closeLog(x)||!w.seqModule()||!w.singletonResult(result){return no,false}
 return sourcewriterlist.Literal[VerificationResult](result),true
}
