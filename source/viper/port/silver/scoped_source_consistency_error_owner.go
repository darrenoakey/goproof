// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original VerificationResult.scala38–73,109–112 and SilverPlugin.reportError.
package silver
import "gobra-direct/viper/deps/sourceoption"
type sourceConsistencyErrorOwner struct{self *ConsistencyError;message string;pos Position;scope sourceoption.Option[Member]}
func sourceConsistencyPositionKnown(p Position)bool{
 if p==NoPosition{return true}
 if s,ok:=p.(*SourcePosition);ok{_,known:=sourceDiagnosticPositionFields(s);return known}
 return false
}
func sourceConsistencyPositionEqual(a,b Position)(bool,bool){
 if !sourceConsistencyPositionKnown(a)||!sourceConsistencyPositionKnown(b){return false,false}
 if a==b{return true,true}
 if a==NoPosition||b==NoPosition{return false,true}
 return sourceDiagnosticPositionEqual(a.(*SourcePosition),b.(*SourcePosition))
}
func sourceNewConsistencyError(message string,pos Position)(*ConsistencyError,bool){
 if !sourceConsistencyPositionKnown(pos){return nil,false}
 if _,known:=SourceCauseStringEqual(message,message);!known{return nil,false}
 // Original AbstractError trait cached=false then canonical scope None.
 scope:=sourceoption.None[Member]()
 e:=NewConsistencyError(message,pos)
 e.sourceConsistency=&sourceConsistencyErrorOwner{self:e,message:message,pos:pos,scope:scope}
 return e,true
}
func sourceConsistencyErrorKnown(e *ConsistencyError)bool{
 if e==nil||e.Self()!=e||e.sourceConsistency==nil{return false}
 o:=e.sourceConsistency
 return o.self==e&&o.message==e.message&&o.pos==e.pos&&sourceConsistencyPositionKnown(o.pos)&&o.scope.Known()&&o.scope.IsEmpty()&&e.Scope().IsEmpty()
}
func sourceConsistencyErrorEqual(a,b AbstractError)(bool,bool){
 x,xok:=a.(*ConsistencyError);y,yok:=b.(*ConsistencyError)
 if !xok||!yok||!sourceConsistencyErrorKnown(x)||!sourceConsistencyErrorKnown(y){return false,false}
 if x==y{return true,true}
 same,known:=SourceCauseStringEqual(x.message,y.message);if !known||!same{return same,known}
 return sourceConsistencyPositionEqual(x.pos,y.pos)
}
func sourceTerminationReportConsistency(x *TerminationPlugin,e *ConsistencyError)bool{
 if _,known:=sourceDefaultPluginFields(x);!known||!sourceConsistencyErrorKnown(e){return false}
 return sourcePluginReportError(x,e,sourceConsistencyErrorEqual,sourceConsistencyPositionEqual)
}
