// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original VerificationResult.scala139–143 TimeoutOccurred.
package silver
import("strconv";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceTimeoutErrorOwner struct{self *TimeoutOccurred;n int64;units string;scope sourceoption.Option[Member]}
func sourceNewTimeoutError(n int64,units string)(*TimeoutOccurred,bool){
 if _,k:=SourceCauseStringEqual(units,units);!k{return nil,false}
 scope:=sourceoption.None[Member]();e:=NewTimeoutOccurred(n,units)
 e.sourceTimeout=&sourceTimeoutErrorOwner{e,n,units,scope};return e,true
}
func sourceTimeoutErrorKnown(e *TimeoutOccurred)bool{
 if e==nil||e.Self()!=e||e.sourceTimeout==nil{return false};o:=e.sourceTimeout
 return o.self==e&&o.n==e.n&&o.units==e.units&&o.scope.Known()&&o.scope.IsEmpty()&&e.Scope().IsEmpty()&&!e.Cached()
}
func sourceTimeoutReadable(e *TimeoutOccurred)(string,bool){
 if !sourceTimeoutErrorKnown(e){return "",false};o:=e.sourceTimeout
 return "Timeout occurred after "+strconv.FormatInt(o.n,10)+" "+o.units,true
}
func ScopedSourceSiliconTimeoutFailure(n int64,units string)(*Failure,bool){
 e,k:=sourceNewTimeoutError(n,units);if !k{return nil,false}
 return sourceNewVerificationFailure(sourcewriterlist.Literal[AbstractError](e))
}
