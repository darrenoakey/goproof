// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// ExecuteRecord original inherited id/defaults and actual statement,
// State, retained path stack assumptions. Selected generated LocalVarDeclStmt.
package silicon
import "gobra-direct/viper/silver"
type sourceMethodExecuteRecordOwner struct{
 self *ExecuteRecord
 stmt silver.Stmt
 assignment *sourceExecutorLocalAssignWitness
 state *State
 assumptions *sourceBuiltinOrderedSet[Term]
}
func sourceMethodExecuteRecordKnown(x *ExecuteRecord)bool{
 if x==nil||x.Self()!=x||x.sourceExecute==nil{return false};o:=x.sourceExecute
 return o.self==x&&sourceExecutorStatementKnown(o.stmt,o.assignment)&&sourceMethodExecutionStateKnown(o.state)&&o.assumptions.known()&&x.value==o.stmt&&x.state==o.state&&x.pcs==nil
}
func(x *ExecuteRecord)requireOrdinaryExecuteRecord(){if x.sourceExecute!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ExecuteRecord raw data held"})}}
func sourceExecutorStatementKnown(stmt silver.Stmt,w *sourceExecutorLocalAssignWitness)bool{
 switch s:=stmt.(type){
 case *silver.LocalVarDeclStmt:return silver.ScopedSourceCfgLocalDeclStmtKnown(s)
 case *silver.LocalVarAssign:return s!=nil&&s.Self()==s&&w!=nil&&w.self==w&&w.assignmentKnown!=nil&&w.assignmentKnown(s)
 }
 return false
}
func sourceMethodNewExecuteRecord(stmt silver.Stmt,s *State,p *LayeredPathConditionStack,w *sourceExecutorLocalAssignWitness)(*ExecuteRecord,bool){
 if !sourceExecutorStatementKnown(stmt,w)||!sourceMethodExecutionStateKnown(s)||!sourcePathStackKnown(p){return nil,false}
 x:=&ExecuteRecord{};x.InitSymbolicRecordBase(x)
 // Original value=v then state=s then p.assumptions current owner.
 x.value=stmt;x.state=s;a:=p.sourceStack.allAssumptions;if !a.known(){return nil,false}
 x.sourceExecute=&sourceMethodExecuteRecordOwner{self:x,stmt:stmt,assignment:w,state:s,assumptions:a}
 return x,sourceMethodExecuteRecordKnown(x)
}
