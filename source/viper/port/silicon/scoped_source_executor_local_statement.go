// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala396–407,430–463 actual source positive generated
// local declaration execution in nonextended state, no-log solver.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/sourceoption")
type sourceExecutorLocalStatementWitness struct{
 self *sourceExecutorLocalStatementWitness
 executor *sourceExecutorModuleWitness
 store *sourceExecutorLocalStoreWitness
 assignment *sourceExecutorLocalAssignWitness
 exhale *sourceExecutorExhaleWitness
 assert *sourceExecutorAssertWitness
 inhale *sourceExecutorInhaleWitness
 duplicate *sourcePathDuplicateWitness
 hooks *sourceNoAnalysisHooksWitness
 noop *sourceNoopAnalysisWitness
 magicWandModule,recordClass func()bool
 log func(*WorkerVerifierImpl)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*ExecuteRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
 debugLabel func(*WorkerVerifierImpl,*State)(sourceoption.Option[string],bool)
 loggerDebug func(*logging.Logger,func()(string,bool))bool
 positionString func(silver.Stmt)(string,bool)
 nodeString func(silver.Stmt)(string,bool)
 stateString func(*DefaultStateFormatter,*State,*LayeredPathConditionStack)(string,bool)
}
func(w *sourceExecutorLocalStatementWitness)known(x *ExecutorT)bool{
 return w!=nil&&w.self==w&&sourceExecutorModuleKnown(x,w.executor)&&w.store.known()&&w.duplicate!=nil&&w.hooks!=nil&&w.noop.known()&&w.magicWandModule!=nil&&w.recordClass!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil&&w.debugLabel!=nil&&w.loggerDebug!=nil&&w.positionString!=nil&&w.nodeString!=nil&&w.stateString!=nil
}
func sourceExecutorLocalLog(v *WorkerVerifierImpl,w *sourceExecutorLocalStatementWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!v.sourceBase.symbEx.Known()||v.sourceBase.symbEx.IsEmpty(){return nil,false};return l,l==v.sourceBase.symbEx.Get()
}
func sourceExecutorLocalStatement(x *ExecutorT,state *State,stmt silver.Stmt,v *WorkerVerifierImpl,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceExecutorLocalStatementWitness)(VerificationResult,bool){
 if !w.known(x)||!sourceMethodExecutionStateKnown(state)||!sourceExecutorStatementKnown(stmt,w)||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase)||q==nil{return nil,false}
 // Original v.symbExLog receiver before new ExecuteRecord class
 // and original stmt,state,v.decider.pcs then openScope.
 log,k:=sourceExecutorLocalLog(v,w);if !k||!w.recordClass(){return nil,false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 rec,k:=sourceMethodNewExecuteRecord(stmt,state,pcs,w);if !k{return nil,false}
 id,k:=w.open(log,rec);if !k{return nil,false}
 // Original independent decider.analysisHooks receiver then another
 // decider.defaultAnalysisInfos getter, stmt.info and actual stmt.
 d,k=v.Decider().(*DefaultDeciderT);if !k{return nil,false}
 h,k:=sourceDefaultDeciderAnalysisHooks(d,w.hooks);if !k{return nil,false}
 d,k=v.Decider().(*DefaultDeciderT);if !k{return nil,false}
 infos,k:=sourceDefaultDeciderAnalysisInfos(d,w.noop);if !k{return nil,false}
 analysis,k:=sourceNoAnalysisEnterNode(h,infos,stmt.Info(),stmt,w.hooks);if !k||analysis!=infos{return nil,false}
 // Original exec2: selected nonextended getExecutionHeap then fresh
 // State.copy; fresh continuation captures original closeScope/Q.
 if !w.magicWandModule(){return nil,false}
 s,k:=sourceExecutorExecutionHeapCopy(state,w.store.states);if !k{return nil,false}
 nextQ:=func(st *State,v1 *WorkerVerifierImpl)(VerificationResult,bool){
  if !w.magicWandModule()||st.sourceInitialState.exhaleExt{return nil,false}
  l,k:=sourceExecutorLocalLog(v1,w);if !k||!w.close(l,id){return nil,false}
  return q(st,v1)
 }
 label,k:=w.debugLabel(v,s);if !k||!label.Known(){return nil,false}
 oldLabel:="missingHeap";if label.IsDefined(){oldLabel=label.Get()};_=oldLabel
 d,k=v.Decider().(*DefaultDeciderT);if !k{return nil,false}
 pcs,k=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 oldPCS,k:=sourcePathStackDuplicate(pcs,w.duplicate);if !k||!sourcePathStackKnown(oldPCS){return nil,false}
 // Original non-Seqn debugging calls, both actual Logger getters
 // independently, format arguments deferred.
 logger:=v.Logger();if logger==nil||!w.loggerDebug(logger,func()(string,bool){
  location,k:=w.positionString(stmt);if !k{return "",false};text,k:=w.nodeString(stmt);return "\nEXECUTE "+location+": "+text,k
 }){return nil,false}
 logger=v.Logger();if logger==nil||!w.loggerDebug(logger,func()(string,bool){
  formatter,k:=v.StateFormatter().(*DefaultStateFormatter);if !k||formatter!=v.sourceBase.formatter{return "",false}
  d,k:=v.Decider().(*DefaultDeciderT);if !k{return "",false};p,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return "",false}
  return w.stateString(formatter,s,p)
 }){return nil,false}
 if !s.sourceInitialState.reserveHeaps.IsEmpty(){return nil,false}
 // Original independent actual prover receivers, by-name no-log.
 d,k=v.Decider().(*DefaultDeciderT);if !k{return nil,false};p,k:=d.Prover().(*Z3ProverStdIOImpl);if !k{return nil,false};if _,k:=sourceZ3BoundOperations(p);!k{return nil,false};p.Comment(func()string{return "[exec]"})
 d,k=v.Decider().(*DefaultDeciderT);if !k{return nil,false};p,k=d.Prover().(*Z3ProverStdIOImpl);if !k{return nil,false};if _,k:=sourceZ3BoundOperations(p);!k{return nil,false}
 p.Comment(func()string{text,k:=w.nodeString(stmt);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual statement formatter unavailable"})};return text})
 // Original independent case extractor after shared execution
 // decorator, selected local declaration or actual local assignment.
 switch stmt:=stmt.(type){
 case *silver.LocalVarDeclStmt:
  next,k:=sourceExecutorLocalDeclaration(s,stmt,v,w.store);if !k{return nil,false}
  return nextQ(next,v)
 case *silver.LocalVarAssign:
  if w.assignment==nil||w.assignment.executor!=w.executor||w.assignment.states!=w.store.states{return nil,false}
  return sourceExecutorLocalAssign(x,s,stmt,v,analysis,nextQ,w.assignment)
 case *silver.Exhale:
  if w.exhale==nil||w.exhale.consumer==nil||w.exhale.executor!=w.executor||w.exhale.consumer.state!=w.store.states{return nil,false}
  return sourceExecutorExhale(x,s,stmt,v,analysis,nextQ,w.exhale)
 case *silver.Assert:
  if w.assert==nil||w.assert.consumer==nil||w.assert.executor!=w.executor||w.assert.consumer.state!=w.store.states{return nil,false}
  return sourceExecutorAssert(x,s,stmt,v,analysis,nextQ,w.assert)
 case *silver.Inhale:
  if w.inhale==nil||w.inhale.executor!=w.executor{return nil,false}
  return sourceExecutorInhale(x,s,stmt,v,analysis,nextQ,w.inhale)
 }
 return nil,false
}
