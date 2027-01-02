// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Message.scala203–215, timeout actual List families.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceExecutionTraceReportOwner struct{self *ExecutionTraceReport;traces,axioms,post sourcewriterlist.List[any]}
func sourceExecutionTraceReportKnown(m *ExecutionTraceReport)bool{
 if m==nil||m.sourceTrace==nil{return false};o:=m.sourceTrace
 return o.self==m&&sourceProgramListMatches(o.traces,m.memberTraces)&&o.axioms.Known()&&o.axioms.IsEmpty()&&len(m.axioms)==0&&o.post.Known()&&o.post.IsEmpty()&&len(m.functionPostAxioms)==0
}
func ScopedSourceNewTimeoutExecutionTraceReport(traces,axioms,post sourcewriterlist.List[any])(*ExecutionTraceReport,bool){
 if !traces.Known()||!axioms.Known()||!axioms.IsEmpty()||!post.Known()||!post.IsEmpty(){return nil,false}
 m:=&ExecutionTraceReport{memberTraces:traces.Values(),axioms:axioms.Values(),functionPostAxioms:post.Values()}
 m.sourceTrace=&sourceExecutionTraceReportOwner{m,traces,axioms,post}
 return m,sourceExecutionTraceReportKnown(m)
}
