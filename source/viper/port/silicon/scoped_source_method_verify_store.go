// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// MethodSupporter.scala73–83 selected List formal/return/scope maps
// and Store.apply, pending original State.copy and body.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceMethodStoreWitness struct{
 self *sourceMethodStoreWitness
 prefix *sourceMethodVerifyPrefixWitness
 deferredPostViolated func(*silver.Method,silver.Exp)(silver.PartialVerificationError,bool)
 store *sourceSpecificationStoreWitness
 fresh *sourceDeciderFreshVarWitness
 sorts *sourceSymbolSortFactory
}
type sourceMethodStoreResult struct{
 self *sourceMethodStoreResult
 prefix *sourceMethodVerifyPrefixOwner
 w *sourceMethodStoreWitness
 postViolated func(silver.Exp)(silver.PartialVerificationError,bool)
 store *MapBackedStore
}
func sourceMethodVerifyStore(o *sourceMethodVerifyPrefixOwner,w *sourceMethodStoreWitness)(*sourceMethodStoreResult,bool){
 if o==nil||o.self!=o||!o.w.known(o.w.supporter)||w==nil||w.self!=w||w.prefix!=o.w||w.deferredPostViolated==nil||!w.store.known()||w.fresh==nil||w.sorts==nil||!sourceMethodQueuedStateKnown(o.state)||!silver.ScopedSourceCfgKnown(o.body){return nil,false}
 // Original fresh unapplied closure captures actual method. No
 // error constructor/module/body demand until original invocation.
 postViolated:=func(e silver.Exp)(silver.PartialVerificationError,bool){return w.deferredPostViolated(o.method,e)}
 local:=func(d *silver.LocalVarDecl)(*silver.LocalVar,bool){if d==nil||d.Self()!=d{return nil,false};x:=d.LocalVar();return x,silver.SourceLocalVarAdmitted(x)}
 family,k:=silver.ScopedSourceSiliconMethodFormalFamily(o.method,true);if !k{return nil,false}
 args,k:=silver.ScopedSourceSiliconDomainSeqList(family);if !k{v,k:=silver.ScopedSourceSiliconDomainSeqVector(family);if !k{return nil,false};return sourceMethodVerifyStoreVector(o,w,postViolated,local,v)}
 ins,k:=sourcewriterlist.MapQualified(args,local);if !k{return nil,false}
 returns,k:=silver.ScopedSourceSiliconMethodFormalList(o.method,false);if !k{return nil,false}
 outs,k:=sourcewriterlist.MapQualified(returns,local);if !k{return nil,false}
 worker,k:=o.w.supporter.verifier.(*WorkerVerifierImpl);if !k||!sourceWorkerVerifierKnown(&worker.WorkerVerifierBase)||w.store.owner!=o.state.sourceInitialState.w.storeHeap{return nil,false}
 // Original Store companion before any of its mapped argument.
 module,k:=sourceStateStoreModule(w.store.owner);if !k||module!=StoreObj{return nil,false}
 fresh:=func(v *silver.LocalVar)(*scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair],bool){
  d,k:=worker.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
  value,k:=sourceDefaultDeciderFreshLocal(d,v,w.fresh,w.sorts);if !k{return nil,false}
  return &scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair]{Key:v,Value:value},true
 }
 first,k:=sourcewriterlist.MapQualified(ins,fresh);if !k{return nil,false}
 second,k:=sourcewriterlist.MapQualified(outs,fresh);if !k{return nil,false}
 combined:=sourcewriterlist.Concat(first,second)
 decls,k:=silver.ScopedSourceSiliconMethodScopedLocalList(o.method);if !k{return nil,false}
 locals,k:=sourcewriterlist.MapQualified(decls,local);if !k{return nil,false}
 last,k:=sourcewriterlist.MapQualified(locals,fresh);if !k{return nil,false}
 pairs:=sourcewriterlist.Concat(combined,last)
 // Original new MapBackedStore(toMap(bindings)), complete List before
 // package receiver and canonical immutable Map.empty concat.
 if !w.store.owner.class("MapBackedStore")||!w.store.packageModule()||!w.store.owner.mapEmpty(){return nil,false}
 keys,k:=scalachamp.NewOps(sourceStateStoreKeyHash,sourceStateStoreKeyEqual,sourceStateStoreKeySame);if !k{return nil,false}
 empty,k:=scala21318treeseqmap.NewEmptySourceTypedTreeSeqMap[silver.AbstractLocalVar,*sourceStateStorePair](keys);if !k{return nil,false}
 values,k:=empty.ConcatPairs(pairs,w.store.pairEqual);if !k{return nil,false}
 g:=&MapBackedStore{};g.sourceStore=&sourceStateStoreOwner{self:g,w:w.store.owner,values:values}
 if !sourceStateStoreKnown(g){return nil,false}
 r:=&sourceMethodStoreResult{prefix:o,w:w,postViolated:postViolated,store:g};r.self=r;return r,true
}

// Original same-family fitting Vector route; exact first formalArgs
// demand already completed before branch on retained concrete family.
func sourceMethodVerifyStoreVector(o *sourceMethodVerifyPrefixOwner,w *sourceMethodStoreWitness,postViolated func(silver.Exp)(silver.PartialVerificationError,bool),local func(*silver.LocalVarDecl)(*silver.LocalVar,bool),args sourcewritervec.SourceWriterEffectVector[*silver.LocalVarDecl])(*sourceMethodStoreResult,bool){
 if args.Len()>32{return nil,false}
 ins,k:=sourcewritervec.Map(args,local);if !k{return nil,false}
 returns,k:=silver.ScopedSourceSiliconMethodFormalVector(o.method,false);if !k||returns.Len()>32{return nil,false}
 outs,k:=sourcewritervec.Map(returns,local);if !k{return nil,false}
 worker,k:=o.w.supporter.verifier.(*WorkerVerifierImpl);if !k||!sourceWorkerVerifierKnown(&worker.WorkerVerifierBase)||w.store.owner!=o.state.sourceInitialState.w.storeHeap{return nil,false}
 module,k:=sourceStateStoreModule(w.store.owner);if !k||module!=StoreObj{return nil,false}
 fresh:=func(v *silver.LocalVar)(*scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair],bool){
  d,k:=worker.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
  value,k:=sourceDefaultDeciderFreshLocal(d,v,w.fresh,w.sorts);if !k{return nil,false}
  return &scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair]{Key:v,Value:value},true
 }
 first,k:=sourcewritervec.Map(ins,fresh);if !k{return nil,false};second,k:=sourcewritervec.Map(outs,fresh);if !k{return nil,false}
 combined,k:=sourcewritervec.Concat(first,second);if !k{return nil,false}
 decls,k:=silver.ScopedSourceSiliconMethodScopedLocalVector(o.method);if !k||decls.Len()>32{return nil,false}
 locals,k:=sourcewritervec.Map(decls,local);if !k{return nil,false};last,k:=sourcewritervec.Map(locals,fresh);if !k{return nil,false}
 pairs,k:=sourcewritervec.Concat(combined,last);if !k{return nil,false}
 if !w.store.owner.class("MapBackedStore")||!w.store.packageModule()||!w.store.owner.mapEmpty(){return nil,false}
 keys,k:=scalachamp.NewOps(sourceStateStoreKeyHash,sourceStateStoreKeyEqual,sourceStateStoreKeySame);if !k{return nil,false}
 empty,k:=scala21318treeseqmap.NewEmptySourceTypedTreeSeqMap[silver.AbstractLocalVar,*sourceStateStorePair](keys);if !k{return nil,false}
 values,k:=empty.ConcatVectorPairs(pairs,w.store.pairEqual);if !k{return nil,false}
 g:=&MapBackedStore{};g.sourceStore=&sourceStateStoreOwner{self:g,w:w.store.owner,values:values}
 if !sourceStateStoreKnown(g){return nil,false};r:=&sourceMethodStoreResult{prefix:o,w:w,postViolated:postViolated,store:g};r.self=r;return r,true
}
