// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original VerificationResult.scala38–118 selected parser/typechecker case classes.
package silver
import "gobra-direct/viper/deps/sourceoption"
type sourceDiagnosticReportOwner struct{self AbstractError;message string;pos Position;scope sourceoption.Option[Member];kind uint8}
func sourceDiagnosticReportFields(x AbstractError)(*sourceDiagnosticReportOwner,bool){
 var o *sourceDiagnosticReportOwner;var msg string;var pos Position;var kind uint8
 switch r:=x.(type){
 case *ParseError:if r==nil||r.Self()!=r{return nil,false};o=r.sourceReport;msg=r.message;pos=r.pos;kind=1
 case *ParseWarning:if r==nil||r.Self()!=r{return nil,false};o=r.sourceReport;msg=r.message;pos=r.pos;kind=2
 case *TypecheckerError:if r==nil||r.Self()!=r{return nil,false};o=r.sourceReport;msg=r.message;pos=r.pos;kind=3
 case *TypecheckerWarning:if r==nil||r.Self()!=r{return nil,false};o=r.sourceReport;msg=r.message;pos=r.pos;kind=4
 default:return nil,false
 }
 if o==nil||o.self!=x||o.kind!=kind||o.message!=msg||o.pos!=pos||!sourceConsistencyPositionKnown(pos)||!o.scope.Known()||!o.scope.IsEmpty()||x.Scope().IsDefined()||x.Cached(){return nil,false}
 _,k:=SourceCauseStringEqual(msg,msg);return o,k
}
func sourceNewDiagnosticReport(kind uint8,message string,pos Position)(AbstractError,bool){
 if !sourceConsistencyPositionKnown(pos){return nil,false}
 if _,k:=SourceCauseStringEqual(message,message);!k{return nil,false}
 scope:=sourceoption.None[Member]()
 switch kind{
 case 1:x:=NewParseError(message,pos);x.sourceReport=&sourceDiagnosticReportOwner{x,message,pos,scope,kind};return x,true
 case 2:x:=NewParseWarning(message,pos);x.sourceReport=&sourceDiagnosticReportOwner{x,message,pos,scope,kind};return x,true
 case 3:x:=NewTypecheckerError(message,pos);x.sourceReport=&sourceDiagnosticReportOwner{x,message,pos,scope,kind};return x,true
 case 4:x:=NewTypecheckerWarning(message,pos);x.sourceReport=&sourceDiagnosticReportOwner{x,message,pos,scope,kind};return x,true
 }
 return nil,false
}
func sourceDiagnosticReportRequired[A AbstractError](kind uint8,message string,pos Position)A{
 r,k:=sourceNewDiagnosticReport(kind,message,pos);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source diagnostic report constructor"})}
 v,k:=r.(A);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source diagnostic report class"})};return v
}
func sourceDiagnosticReportReadable(x AbstractError)(string,bool){
 o,k:=sourceDiagnosticReportFields(x);if !k{return "",false}
 message:=o.message
 pos,k:=sourceDiagnosticPositionString(o.pos);if !k{return "",false}
 switch o.kind{
 case 1:return "Parse error: "+message+" ("+pos+")",true
 case 2:return "Parse warning: "+message+" ("+pos+")",true
 case 3:return message+" ("+pos+")",true
 case 4:return "Type checker warning: "+message+" ("+pos+")",true
 }
 return "",false
}
