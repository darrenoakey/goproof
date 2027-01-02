// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Executor.scala464–470,822–826 selected local assignment,
// Var/Literal rhs and dependency-analysis=false; inherited debug Lazy.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceExecutorLocalAssignWitness struct{
 self *sourceExecutorLocalAssignWitness
 executor *sourceExecutorModuleWitness
 states *sourceMethodNestedStateWitness
 evaluator *sourceEvaluatorBooleanWitness
 config func()(*Config,bool)
 debug func(*Config)(bool,bool)
 dependency *sourceConfigDependencyWitness
 assignmentKnown func(*silver.LocalVarAssign)bool
 extractor func(*silver.LocalVarAssign)bool
 assignmentFailedModule func()bool
 assignmentFailed func(*silver.LocalVarAssign)(silver.PartialVerificationError,bool)
}
func(w *sourceExecutorLocalAssignWitness)known(x *ExecutorT)bool{
 return w!=nil&&w.self==w&&sourceExecutorModuleKnown(x,w.executor)&&w.states.known()&&w.evaluator!=nil&&w.config!=nil&&w.debug!=nil&&w.dependency!=nil&&w.assignmentKnown!=nil&&w.extractor!=nil&&w.assignmentFailedModule!=nil&&w.assignmentFailed!=nil
}
func sourceExecutorSelectedDebug(x *ExecutorT,v *WorkerVerifierImpl,w *sourceExecutorLocalAssignWitness)(bool,bool){
 if !w.known(x){return false,false}
 return sourceExecutorDebugKnown(x,v,w.executor,w.config,w.debug)
}
func sourceExecutorDebugKnown(x *ExecutorT,v *WorkerVerifierImpl,module *sourceExecutorModuleWitness,config func()(*Config,bool),debug func(*Config)(bool,bool))(bool,bool){
 if !sourceExecutorModuleKnown(x,module)||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase)||config==nil||debug==nil{return false,false}
 o:=x.sourceExecutor
 return x.debugOn.GetQualified(func()(bool,bool){
  c,k:=config();if !k||c==nil||c!=v.sourceBase.config{return false,false}
  enabled,k:=debug(c);if !k{return false,false};o.debugKnown=true;o.debug=enabled;return enabled,true
 },func(value bool)bool{return o.debugKnown&&o.debug==value})
}
func sourceExecutorSsaifySelectedRhs(rhs Term,rhsExp silver.Exp,rhsExpNew sourceoption.Option[silver.Exp],name string,typ silver.Type,v *WorkerVerifierImpl,s *State,infos *NoopAnalysisInfosT,w *sourceExecutorLocalAssignWitness)(*sourceStateStorePair,bool){
 if !sourceSelectedTermKnown(rhs)||!sourceEvaluatorSimpleExpressionKnown(rhsExp)||!rhsExpNew.Known()||!sourceMethodExecutionStateKnown(s)||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return nil,false}
 // Actual original Var or Literal guard before independent current
 // Verifier.config dependency getter; other RHS case remains held.
 if _,variable:=rhs.(*Var);!variable{if _,literal:=rhs.(Literal);!literal{return nil,false}}
 c,k:=w.config();if !k||c==nil||c!=v.sourceBase.config{return nil,false}
 enabled,k:=sourceConfigDependencyEnabled(c,w.dependency);if !k||enabled{return nil,false}
 // Original fresh (rhs,rhsExpNew). name/typ already demanded by caller.
 _,_=name,typ
 return &sourceStateStorePair{term:rhs,exp:rhsExpNew},true
}
func sourceExecutorLocalAssign(x *ExecutorT,s *State,ass *silver.LocalVarAssign,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceExecutorLocalAssignWitness)(VerificationResult,bool){
 if !w.known(x)||!sourceMethodExecutionStateKnown(s)||ass==nil||ass.Self()!=ass||!w.assignmentKnown(ass)||q==nil||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase)||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return nil,false}
 // Actual assignment extractor before stable x and rhs occurrences.
 if !w.extractor(ass){return nil,false}
 local,k:=ass.Lhs().(*silver.LocalVar);if !k||!silver.SourceLocalVarAdmitted(local){return nil,false};rhs:=ass.Rhs();if !sourceEvaluatorSimpleExpressionKnown(rhs){return nil,false}
 debug,k:=sourceExecutorSelectedDebug(x,v,w);if !k||debug{return nil,false}
 // Original eval receiver then s0,rhs,AssignmentFailed companion and
 // deferred partial error; actual evaluator selected leaf.
 evaluator,k:=sourceEvaluatorModule(w.evaluator.module);if !k||!w.assignmentFailedModule(){return nil,false}
 pve,k:=w.assignmentFailed(ass);if !k{return nil,false}
 return sourceEvaluatorBoolean(evaluator,s,rhs,pve,v,infos,func(s1 *State,tRhs Term,rhsNew sourceoption.Option[silver.Exp],v1 *WorkerVerifierImpl)(VerificationResult,bool){
  // Original ssaifyRhs receives independently demanded x.name/x.typ
  // and original outer v, not v1. Selected returns actual fresh tuple.
  pair,k:=sourceExecutorSsaifySelectedRhs(tRhs,rhs,rhsNew,local.Name(),local.Typ(),v,s1,infos,w);if !k{return nil,false}
  t,e:=pair.term,pair.exp
  debug,k:=sourceExecutorSelectedDebug(x,v,w);if !k||debug{return nil,false}
  // Original s1a.copy(g = s1a.g + (x,(t,e))): captured Store
  // receiver, fresh nested Tuple2 and fresh outer Tuple2 (no ArrowAssoc).
  o:=s1.sourceInitialState;g:=o.store;if !sourceStateStoreKnown(g){return nil,false}
  binding:=&sourceStateStorePair{term:t,exp:e}
  entry:=&scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair]{Key:local,Value:binding}
  if !g.sourceStore.w.class("MapBackedStore"){return nil,false}
  values,k:=g.sourceStore.values.Updated(entry.Key,entry.Value);if !k{return nil,false}
  next:=&MapBackedStore{};next.sourceStore=&sourceStateStoreOwner{self:next,w:g.sourceStore.w,values:values};if !sourceStateStoreKnown(next){return nil,false}
  old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
  s2,k:=sourceMethodNestedCopyWithStore(s1,old,o.heap,next,101,w.states);if !k{return nil,false}
  return q(s2,v1)
 },w.evaluator)
}
