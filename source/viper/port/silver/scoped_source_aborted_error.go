// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original VerificationResult.scala145–151 actual retained Throwable.
package silver
import("reflect";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceAbortedErrorOwner struct{self *AbortedExceptionally;cause any;scope sourceoption.Option[Member];readable func()(string,bool)}
func sourceAbortedCauseSame(a,b any)bool{
 l,r:=reflect.ValueOf(a),reflect.ValueOf(b)
 return l.IsValid()&&r.IsValid()&&l.Kind()==reflect.Pointer&&l.Type()==r.Type()&&!l.IsNil()&&!r.IsNil()&&l.Pointer()==r.Pointer()
}
func ScopedSourceNewAbortedFailure(cause any,readable func()(string,bool))(*Failure,bool){
 if !sourceAbortedCauseSame(cause,cause)||readable==nil{return nil,false}
 scope:=sourceoption.None[Member]();e:=NewAbortedExceptionally(cause);e.sourceAborted=&sourceAbortedErrorOwner{e,cause,scope,readable}
 return sourceNewVerificationFailure(sourcewriterlist.Literal[AbstractError](e))
}
func sourceAbortedErrorKnown(e *AbortedExceptionally)bool{
 if e==nil||e.Self()!=e||e.sourceAborted==nil{return false};o:=e.sourceAborted
 return o.self==e&&sourceAbortedCauseSame(o.cause,e.cause)&&o.scope.Known()&&o.scope.IsEmpty()&&e.Scope().IsEmpty()&&!e.Cached()&&o.readable!=nil
}
func sourceAbortedReadable(e *AbortedExceptionally)(string,bool){
 if !sourceAbortedErrorKnown(e){return "",false};return e.sourceAborted.readable()
}
