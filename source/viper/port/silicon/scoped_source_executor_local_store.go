// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala430–463 selected non-extended heap copy and
// generated local declaration fresh binding/Store.plus/State.copy.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceExecutorLocalStoreWitness struct{
 self *sourceExecutorLocalStoreWitness
 states *sourceMethodNestedStateWitness
 fresh *sourceDeciderFreshVarWitness
 sorts *sourceSymbolSortFactory
 localExtractor func(*silver.LocalVarDeclStmt)bool
 arrowPredef func()bool
 arrowLocal func(*silver.LocalVar)bool
}
func(w *sourceExecutorLocalStoreWitness)known()bool{return w!=nil&&w.self==w&&w.states.known()&&w.fresh!=nil&&w.sorts!=nil&&w.localExtractor!=nil&&w.arrowPredef!=nil&&w.arrowLocal!=nil}
func sourceExecutorExecutionHeapCopy(s *State,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s)||s.sourceInitialState.exhaleExt||!w.known(){return nil,false}
 // Original magicWandSupporter.getExecutionHeap returns exact h on
 // false exhaleExt, followed by fresh State.copy(h=...).
 o:=s.sourceInitialState;old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
 return sourceMethodNestedCopy(s,old,o.heap,102,w)
}
func sourceExecutorLocalDeclaration(s *State,stmt *silver.LocalVarDeclStmt,v *WorkerVerifierImpl,w *sourceExecutorLocalStoreWitness)(*State,bool){
 if !w.known()||!sourceMethodExecutionStateKnown(s)||!silver.ScopedSourceCfgLocalDeclStmtKnown(stmt)||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase){return nil,false}
 // Original extractor and decl.localVar, then actual decider.fresh(x).
 if !w.localExtractor(stmt){return nil,false}
 decl:=stmt.Decl();if decl==nil{return nil,false};x:=decl.LocalVar();if !silver.SourceLocalVarAdmitted(x){return nil,false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
 fresh,k:=sourceDefaultDeciderFreshLocal(d,x,w.fresh,w.sorts);if !k{return nil,false}
 // Original val (t,newExp) destructuring then captured s.g receiver
 // before ArrowAssoc implicit conversion and fresh nested Tuple2.
 o:=s.sourceInitialState;g:=o.store;if !sourceStateStoreKnown(g)||!w.arrowPredef()||!w.arrowLocal(x){return nil,false}
 t,e:=fresh.term,fresh.exp;binding:=&sourceStateStorePair{term:t,exp:e}
 pair:=&scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair]{Key:x,Value:binding}
 // Original MapBackedStore.+ new class before map + entry.
 if !g.sourceStore.w.class("MapBackedStore"){return nil,false}
 values,k:=g.sourceStore.values.Updated(pair.Key,pair.Value);if !k{return nil,false}
 next:=&MapBackedStore{};next.sourceStore=&sourceStateStoreOwner{self:next,w:g.sourceStore.w,values:values};if !sourceStateStoreKnown(next){return nil,false}
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
 return sourceMethodNestedCopyWithStore(s,old,o.heap,next,101,w.states)
}
