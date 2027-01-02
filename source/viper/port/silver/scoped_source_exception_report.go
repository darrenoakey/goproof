// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Message.scala217–221 actual retained Throwable.
package silver
type sourceExceptionReportOwner struct{self *ExceptionReport;throwable any;render func()(string,bool)}
func ScopedSourceNewExceptionReport(throwable any,render func()(string,bool))(*ExceptionReport,bool){
 if !sourceAbortedCauseSame(throwable,throwable)||render==nil{return nil,false}
 m:=&ExceptionReport{};m.sourceException=&sourceExceptionReportOwner{m,throwable,render}
 return m,true
}
func ScopedSourceExceptionReportThrowable(m *ExceptionReport)(any,bool){
 if m==nil||m.e!=nil||m.sourceException==nil{return nil,false};o:=m.sourceException
 if o.self!=m||!sourceAbortedCauseSame(o.throwable,o.throwable)||o.render==nil{return nil,false}
 return o.throwable,true
}
func sourceExceptionReportString(m *ExceptionReport)(string,bool){
 if _,k:=ScopedSourceExceptionReportThrowable(m);!k{return "",false}
 text,k:=m.sourceException.render();if !k{return "",false}
 return "exception_report(e="+text+")",true
}
