// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PredicateVerificationUnit.scala108–113 selected State.copy.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/deps/scalachamp")

type sourcePredicateStateWitness struct{
 self *sourcePredicateStateWitness
 store *sourceSpecificationStoreWitness
 state *sourceSpecificationStateWitness
 heapDefault func(*DefaultHeapSupporterT)(bool,bool)
}
func(w *sourcePredicateStateWitness)known()bool{return w!=nil&&w.self==w&&w.store.known()&&w.state.known()&&w.heapDefault!=nil}
type sourcePredicateStateOwner struct{self *State;arguments *sourcePredicateVerifyArguments;w *sourcePredicateStateWitness;store *MapBackedStore;heap *ListBackedHeap;old scala21318treeseqmap.SourceValueTreeSeqMap}
func sourcePredicateStateKnown(s *State)bool{
 if s==nil||s.sourceInitialState==nil{return false}
 o:=s.sourceInitialState;v:=o.predicateVerification
 if v==nil||v.self!=s||!v.w.known()||v.arguments==nil||v.arguments.self!=v.arguments||!sourceInitialStateKnown(v.arguments.state)||!sourceMemberStateFieldsKnown(s,o)||o.functionRecorder!=nil||o.specification!=nil||o.recorder!=v.arguments.recorder||!sourceNoopRecorderKnown(o.recorder)||o.store!=v.store||o.heap!=v.heap||!v.old.Known(){return false}
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap)
 return k&&old==v.old&&o.args.member.Get()==v.arguments.predicate
}
func sourcePredicateStore(p *sourcePredicateVerifyArguments,w *sourceSpecificationStoreWitness)(*MapBackedStore,bool){
 if p==nil||p.self!=p||!p.pairs.Known()||!w.known(){return nil,false}
 // Original Store.apply(Iterable) actual module, new MapBackedStore
 // class, package toMap and immutable Map.empty ++ actual argVars.
 module,k:=sourceStateStoreModule(w.owner);if !k||module!=StoreObj||!w.owner.class("MapBackedStore")||!w.packageModule()||!w.owner.mapEmpty(){return nil,false}
 keys,k:=scalachamp.NewOps(sourceStateStoreKeyHash,sourceStateStoreKeyEqual,sourceStateStoreKeySame);if !k{return nil,false}
 empty,k:=scala21318treeseqmap.NewEmptySourceTypedTreeSeqMap[silver.AbstractLocalVar,*sourceStateStorePair](keys);if !k{return nil,false}
 values,k:=empty.ConcatPairs(p.pairs,w.pairEqual);if !k{return nil,false}
 x:=&MapBackedStore{};x.sourceStore=&sourceStateStoreOwner{self:x,w:w.owner,values:values};return x,sourceStateStoreKnown(x)
}
func sourcePredicateVerifyState(p *sourcePredicateVerifyArguments,w *sourcePredicateStateWitness)(*State,bool){
 if p==nil||p.self!=p||!w.known()||!sourceInitialStateKnown(p.state)||!sourcePredicateSupporterKnown(p.supporter)||!sourceNoopRecorderKnown(p.recorder)||p.state.sourceInitialState.args.member.Get()!=p.predicate{return nil,false}
 prior:=p.state.sourceInitialState
 if w.store.owner!=prior.w.storeHeap{return nil,false}
 g,k:=sourcePredicateStore(p,w.store);if !k{return nil,false}
 m,k:=p.supporter.verifier.(*DefaultMainVerifierImpl);if !k||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase){return nil,false}
 hs,k:=m.HeapSupporter().(*DefaultHeapSupporterT);if !k||hs!=m.sourceBase.heap||hs!=DefaultHeapSupporter{return nil,false}
 if _,k:=silver.ScopedSourceProgramFieldsOf(prior.args.program);!k{return nil,false}
 // Actual omitted mayDefineNewVars default after explicit arguments.
 def,k:=w.heapDefault(hs);if !k||!def{return nil,false}
 h,k:=sourceStateHeapEmpty(prior.w.storeHeap);if !k{return nil,false}
 sw:=w.state
 old,k:=scala21318treeseqmap.NewSourceValueTreeSeqEmptyLiteral(func()bool{
  module,k:=sw.stateModule();if !k||module!=StateObj||module.sourceState==nil||module.sourceState.w!=prior.w{return false}
  actual,k:=sw.oldHeapsValue(module);if !k||actual==nil{return false};same,k:=prior.w.empty.same(actual,module.sourceState.oldHeapsModule);return k&&same
 },sw.mapVarargs,sw.mapIterator);if !k{return nil,false}
 // Original explicit g,h,oldHeaps,functionRecorder then omitted
 // generated copy accessors in primary declaration order.
 for i:=1;i<=50;i++{if i==1||i==2||i==8||i==21{continue};if !sw.defaults(p.state,i){return nil,false}}
 if !sw.class(){return nil,false}
 next:=&State{}
 o:=&sourceInitialStateOwner{
  self:next,w:prior.w,args:prior.args,store:g,heap:h,oldHeaps:old,debugOldHeaps:prior.debugOldHeaps,
  ssCache:prior.ssCache,pmCache:prior.pmCache,currentBlock:prior.currentBlock,temporaryHeapRecord:prior.temporaryHeapRecord,
  parallelize:prior.parallelize,recordVisited:prior.recordVisited,retrying:prior.retrying,underJoin:prior.underJoin,
  conserving:prior.conserving,recordPossible:prior.recordPossible,triggerExp:prior.triggerExp,isEvalInOld:prior.isEvalInOld,
  exhaleExt:prior.exhaleExt,isInPackage:prior.isInPackage,assertReadOnly:prior.assertReadOnly,smDomainNeeded:prior.smDomainNeeded,
  visited:prior.visited,methodCfg:prior.methodCfg,invariantContexts:prior.invariantContexts,reserveHeaps:prior.reserveHeaps,
  arps:prior.arps,quantified:prior.quantified,packaging:prior.packaging,recorder:p.recorder,
  possible:prior.possible,partiallyConsumed:prior.partiallyConsumed,scaling:prior.scaling,scalingExp:prior.scalingExp,
  reserveCfgs:prior.reserveCfgs,cache:prior.cache,qpTag:prior.qpTag,retryLevel:prior.retryLevel,
 }
 // Original predicate member is neither Method nor Function, so
 // upper bound true without current Config respect argument.
 _,o.methodVerification=o.args.member.Get().(*silver.Method);if _,fn:=o.args.member.Get().(*silver.Function);fn{return nil,false};o.mayUpper=true
 o.lastRetry=o.retryLevel==0;o.recordingHeaps=o.temporaryHeapRecord.IsDefined()
 o.predicateVerification=&sourcePredicateStateOwner{self:next,arguments:p,w:w,store:g,heap:h,old:old};next.sourceInitialState=o
 debug,k:=sw.debug();if !k||debug{return nil,false};return next,sourcePredicateStateKnown(next)
}
