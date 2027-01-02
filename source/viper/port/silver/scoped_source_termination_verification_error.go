// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationErrors.scala20–56 and FunctionCheck.scala226–229.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceTerminationVerificationErrorOwner struct{
 self AbstractTerminationError; offending ErrorNode; reason ErrorReason;cached bool
 scope sourceoption.Option[Member];contexts sourcewriterlist.List[FailureContext]
 id,text string;kind uint8
}
func sourceTerminationVerificationReasonKnown(r ErrorReason)bool{
 switch x:=r.(type){case *AssertionFalse:return sourceAssertionFalseKnown(x);case *InsufficientPermission:return sourceInsufficientPermissionKnown(x);case TerminationErrorReason:_,k:=sourceTerminationReasonOwnerOf(x);return k}
 return false
}
func sourceTerminationVerificationErrorFields(x AbstractTerminationError)(*sourceTerminationVerificationErrorOwner,bool){
 var o *sourceTerminationVerificationErrorOwner;var text string;var kind uint8
 switch e:=x.(type){
 case *FunctionTerminationError:if e==nil||e.Self()!=e{return nil,false};o=e.sourceError;text="Function might not terminate.";kind=1
 case *MethodTerminationError:if e==nil||e.Self()!=e{return nil,false};o=e.sourceError;text="Method might not terminate.";kind=2
 case *LoopTerminationError:if e==nil||e.Self()!=e{return nil,false};o=e.sourceError;text="Loop might not terminate.";kind=3
 default:return nil,false
 }
 if o==nil||o.self!=x||o.kind!=kind||o.id!="termination.failed"||o.text!=text||o.offending!=x.OffendingNode()||o.reason!=x.Reason()||o.cached!=x.Cached()||!sourcePureFunctionNodeOwned(o.offending)||!sourceTerminationVerificationReasonKnown(o.reason)||!sourceVerificationScopeMatches(o.scope,x.Scope())||!sourceProgramListMatches(o.contexts,x.FailureContexts()){return nil,false}
 return o,true
}
func sourceNewTerminationVerificationError(kind uint8,n ErrorNode,r ErrorReason,cached bool)(AbstractTerminationError,bool){
 if !sourcePureFunctionNodeOwned(n)||!sourceTerminationVerificationReasonKnown(r){return nil,false}
 // Original inherited AbstractError None scope, VerificationError
 // Seq() failureContexts, AbstractTerminationError eager id, concrete text.
 scope:=sourceoption.None[Member]();contexts:=sourcewriterlist.Nil[FailureContext]()
 id:="termination.failed"
 switch kind{
 case 1:x:=NewFunctionTerminationError(n,r,cached);x.sourceError=&sourceTerminationVerificationErrorOwner{x,n,r,cached,scope,contexts,id,"Function might not terminate.",kind};return x,true
 case 2:x:=NewMethodTerminationError(n,r,cached);x.sourceError=&sourceTerminationVerificationErrorOwner{x,n,r,cached,scope,contexts,id,"Method might not terminate.",kind};return x,true
 case 3:x:=NewLoopTerminationError(n,r,cached);x.sourceError=&sourceTerminationVerificationErrorOwner{x,n,r,cached,scope,contexts,id,"Loop might not terminate.",kind};return x,true
 }
 return nil,false
}
// Source selected formatters and mutable context/scope consumers are
// not qualified through raw native compatibility pathways.
func(b *AbstractTerminationErrorBase)String()string{return b.AbstractVerificationErrorBase.String()}
func(b *AbstractTerminationErrorBase)LoggableMessage()string{return b.AbstractVerificationErrorBase.LoggableMessage()}
func(b *AbstractTerminationErrorBase)ReadableMessage2(id,pos bool)string{return b.AbstractVerificationErrorBase.ReadableMessage2(id,pos)}
func(b *AbstractTerminationErrorBase)TransformedError()AbstractError{return b.AbstractVerificationErrorBase.TransformedError()}
func(b *AbstractTerminationErrorBase)SetScope(s rt.Option[Member]){if b.sourceError!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error scope mutation held"})};b.AbstractVerificationErrorBase.SetScope(s)}
func(b *AbstractTerminationErrorBase)SetFailureContexts(v []FailureContext){if b.sourceError!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source termination error context mutation held"})};b.AbstractVerificationErrorBase.SetFailureContexts(v)}
func sourceFunctionTerminationErrTrafo(call *FuncApp)(*ErrTrafo,bool){
 if _,k:=sourceProgramFunctionAppArgs(call);!k{return nil,false}
 // Actual total partial function selected AssertFailed or previously
 // qualified nonmatching concrete Termination errors (identity fallback).
 known:=func(e AbstractVerificationError)bool{
   if a,k:=e.(*AssertFailed);k{return sourceAssertFailedKnown(a)}
   if x,k:=e.(AbstractTerminationError);k{_,known:=sourceTerminationVerificationErrorFields(x);return known}
   return false
 }
 pf,k:=newSourceErrorPF(func(e AbstractVerificationError)(bool,bool){return true,known(e)},func(e AbstractVerificationError)(AbstractVerificationError,bool){
   if !known(e){return nil,false}
   if a,k:=e.(*AssertFailed);k{o:=a.sourceAssertFailed;return sourceNewTerminationVerificationError(1,call,o.reason,o.cached)}
   return e,true
 })
 if !k{return nil,false};return sourceNewErrTrafo(pf)
}
