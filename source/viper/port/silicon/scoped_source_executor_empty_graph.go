// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala120–132,224–258,374–394 actual selected empty
// StatementBlock and no edges, false block messages.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceExecutorEmptyGraphWitness struct{
 self *sourceExecutorEmptyGraphWitness
 module *sourceExecutorModuleWitness
 kind *silver.ScopedSourceCfgKindWitness
 config func()(*Config,bool)
 blockMessages func(*Config)(bool,bool)
 statementExtractor func(silver.SilverBlock)bool
 local *sourceExecutorLocalStatementWitness
 magicWandModule func()bool
 seqEmpty func()bool
 ifFailedEta func()bool
 joinID func(*rt.EnumValue)(int32,bool)
 joinAll func()(*rt.EnumValue,bool)
 seqExtractor func()bool
}
func(w *sourceExecutorEmptyGraphWitness)known(x *ExecutorT)bool{return w!=nil&&w.self==w&&sourceExecutorModuleKnown(x,w.module)&&w.kind!=nil&&w.config!=nil&&w.blockMessages!=nil&&w.statementExtractor!=nil&&w.magicWandModule!=nil&&w.seqEmpty!=nil&&w.ifFailedEta!=nil&&w.joinID!=nil&&w.joinAll!=nil&&w.seqExtractor!=nil}
func sourceExecutorEmptyGraph(x *ExecutorT,s *State,graph *silver.SilverCfg,v *WorkerVerifierImpl,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceExecutorEmptyGraphWitness)(VerificationResult,bool){
 if !w.known(x)||!sourceMethodExecutionStateKnown(s)||!silver.ScopedSourceCfgKnown(graph)||s.sourceInitialState.methodCfg!=graph||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase)||q==nil{return nil,false}
 // Original exec(s,graph.entry,cfg.Kind.Normal,v,None,nextPathId).
 block,k:=silver.ScopedSourceCfgEntry(graph);if !k{return nil,false}
 kind,k:=silver.ScopedSourceCfgKindNormal(w.kind);if !k||kind==nil{return nil,false}
 joinPoint:=sourceoption.None[silver.SilverBlock]()
 path,k:=sourceExecutorNextPathId(x,w.module);if !k{return nil,false}
 // Selected block exec: two independent None and original sLocal.
 blockLabel:=sourceoption.None[string]();methodName:=sourceoption.None[string]();sLocal:=s
 cfg,k:=w.config();if !k||cfg!=v.sourceBase.config{return nil,false}
 messages,k:=w.blockMessages(cfg);if !k||messages{return nil,false}
 // Original StatementBlock extractor then execs; empty List returns Q.
 b,k:=block.(*silver.StatementBlock[silver.Stmt,silver.Exp]);if !k||!w.statementExtractor(block){return nil,false}
 stmts,k:=silver.ScopedSourceCfgStatementBlockStatements(b);if !k{return nil,false}
 executed,k:=sourceExecutorSelectedStatements(x,sLocal,stmts,v,func(s1 *State,v1 *WorkerVerifierImpl)(VerificationResult,bool){
  // Original continuation after execs(empty): magicWandSupporter
  // getOutEdges on actual state; non-extended case only.
  if !w.magicWandModule()||s1.sourceInitialState.exhaleExt{return nil,false}
  edges,k:=silver.ScopedSourceCfgExecEmptyOutEdges(s1.sourceInitialState.methodCfg,block,w.seqEmpty);if !k||!w.ifFailedEta(){return nil,false}
  // Original follows computes jp via independent moreJoins.id and
  // JoinMode.All.id; selected empty edges headOption.flatMap keeps None.
  mode,k:=w.joinID(s1.sourceInitialState.args.moreJoins);if !k{return nil,false}
  all,k:=w.joinAll();if !k||all==nil{return nil,false};allID,k:=w.joinID(all);if !k{return nil,false}
  jp:=sourceoption.None[silver.SilverBlock]()
  if mode>=allID{if !edges.IsEmpty(){return nil,false};head:=sourceoption.None[silver.SilverEdge]();if !head.IsEmpty(){return nil,false}}
  // Original tuple then Seq() pattern retained actual module/extractor.
  pair:=&struct{edges sourcewriterlist.List[silver.SilverEdge];jp sourceoption.Option[silver.SilverBlock]}{edges,jp}
  if !w.seqExtractor()||!pair.edges.IsEmpty()||!pair.jp.IsEmpty(){return nil,false}
  return q(s1,v1)
 },w.local);if !k{return nil,false}
 // Original independent generateBlockMessages again, false short-circuit.
 cfg,k=w.config();if !k||cfg!=v.sourceBase.config{return nil,false}
 messages,k=w.blockMessages(cfg);if !k||messages||!blockLabel.IsEmpty()||!methodName.IsEmpty()||!joinPoint.IsEmpty(){return nil,false}
 _=path
 return executed,true
}

// Original execs: actual List.nonEmpty then head, exec Q captures
// tail only when the previous statement continuation runs. Selected
// generated local declaration route; other positive statements held.
func sourceExecutorSelectedStatements(x *ExecutorT,s *State,stmts sourcewriterlist.List[silver.Stmt],v *WorkerVerifierImpl,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceExecutorLocalStatementWitness)(VerificationResult,bool){
 if !stmts.Known()||!sourceMethodExecutionStateKnown(s)||q==nil{return nil,false};if stmts.IsEmpty(){return q(s,v)}
 stmt,k:=sourcewriterlist.Head(stmts).(*silver.LocalVarDeclStmt);if !k||!silver.ScopedSourceCfgLocalDeclStmtKnown(stmt)||!w.known(x){return nil,false}
 return sourceExecutorLocalStatement(x,s,stmt,v,func(s1 *State,v1 *WorkerVerifierImpl)(VerificationResult,bool){return sourceExecutorSelectedStatements(x,s1,sourcewriterlist.DropOne(stmts),v1,q,w)},w)
}
