// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// ExecuteRecord original inherited id/defaults and actual statement,
// State, retained path stack assumptions. Selected generated LocalVarDeclStmt.
package silicon
import "gobra-direct/viper/silver"
type sourceMethodExecuteRecordOwner struct{
 self *ExecuteRecord
 stmt silver.Stmt
 w *sourceExecutorLocalStatementWitness
 state *State
 assumptions *sourceBuiltinOrderedSet[Term]
}
func sourceMethodExecuteRecordKnown(x *ExecuteRecord)bool{
 if x==nil||x.Self()!=x||x.sourceExecute==nil{return false};o:=x.sourceExecute
 return o.self==x&&sourceExecutorStatementKnown(o.stmt,o.w)&&sourceMethodExecutionStateKnown(o.state)&&o.assumptions.known()&&x.value==o.stmt&&x.state==o.state&&x.pcs==nil
}
func(x *ExecuteRecord)requireOrdinaryExecuteRecord(){if x.sourceExecute!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ExecuteRecord raw data held"})}}
func sourceExecutorStatementKnown(stmt silver.Stmt,w *sourceExecutorLocalStatementWitness)bool{
 if w==nil||w.self!=w{return false}
 switch s:=stmt.(type){
 case *silver.LocalVarDeclStmt:return silver.ScopedSourceCfgLocalDeclStmtKnown(s)
 case *silver.LocalVarAssign:a:=w.assignment;return s!=nil&&s.Self()==s&&a!=nil&&a.self==a&&a.assignmentKnown!=nil&&a.assignmentKnown(s)
 case *silver.Exhale:e:=w.exhale;return s!=nil&&s.Self()==s&&e!=nil&&e.self==e&&e.statementKnown!=nil&&e.statementKnown(s)
 case *silver.Assert:a:=w.assert;return s!=nil&&s.Self()==s&&a!=nil&&a.self==a&&a.statementKnown!=nil&&a.statementKnown(s)
 case *silver.Inhale:i:=w.inhale;return s!=nil&&s.Self()==s&&i!=nil&&i.self==i&&i.statementKnown!=nil&&i.statementKnown(s)
 }
 return false
}
func sourceMethodNewExecuteRecord(stmt silver.Stmt,s *State,p *LayeredPathConditionStack,w *sourceExecutorLocalStatementWitness)(*ExecuteRecord,bool){
 if !sourceExecutorStatementKnown(stmt,w)||!sourceMethodExecutionStateKnown(s)||!sourcePathStackKnown(p){return nil,false}
 x:=&ExecuteRecord{};x.InitSymbolicRecordBase(x)
 // Original value=v then state=s then p.assumptions current owner.
 x.value=stmt;x.state=s;a:=p.sourceStack.allAssumptions;if !a.known(){return nil,false}
 x.sourceExecute=&sourceMethodExecuteRecordOwner{self:x,stmt:stmt,w:w,state:s,assumptions:a}
 return x,sourceMethodExecuteRecordKnown(x)
}
