// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original VerificationError.scala324–330/665–670 and
// PredicateInstanceErrors.scala16–24 selected source owners.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceInsufficientPermissionOwner struct{self *InsufficientPermission;offending LocationAccess;id string}
func sourceNewInsufficientPermission(n LocationAccess)(*InsufficientPermission,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 x:=NewInsufficientPermission(n);x.sourcePermissionError=&sourceInsufficientPermissionOwner{x,n,"insufficient.permission"};return x,true
}
func sourceInsufficientPermissionKnown(x *InsufficientPermission)bool{
 if x==nil||x.Self()!=x||x.sourcePermissionError==nil{return false}
 o:=x.sourcePermissionError;return o.self==x&&o.offending==x.offendingNode&&sourcePureFunctionNodeOwned(o.offending)&&o.id=="insufficient.permission"
}
func sourcePIErrorReasonKnown(r ErrorReason)bool{
 if x,k:=r.(*FeatureUnsupported);k{return sourceSiliconUnsupportedKnown(x)}
 if p,k:=r.(*InsufficientPermission);k{return sourceInsufficientPermissionKnown(p)}
 return sourceTerminationVerificationReasonKnown(r)
}
type sourcePreconditionErrorOwner struct{self *PreconditionInAppFalse;offending *FuncApp;reason ErrorReason;cached bool;scope sourceoption.Option[Member];contexts sourcewriterlist.List[FailureContext];id,text string}
func sourceNewPreconditionError(n *FuncApp,r ErrorReason,cached bool)(*PreconditionInAppFalse,bool){
 if _,k:=sourceProgramFunctionAppArgs(n);!k||!sourcePIErrorReasonKnown(r){return nil,false}
 // Original inherited scope None, failureContexts Nil, then eager id
 // and text using actual offendingNode.funcname.
 scope:=sourceoption.None[Member]();contexts:=sourcewriterlist.Nil[FailureContext]()
 id:="application.precondition";text:="Precondition of function "+n.Funcname()+" might not hold."
 x:=NewPreconditionInAppFalse(n,r,cached);x.sourcePrecondition=&sourcePreconditionErrorOwner{x,n,r,cached,scope,contexts,id,text};return x,true
}
func sourcePreconditionErrorKnown(x *PreconditionInAppFalse)bool{
 if x==nil||x.Self()!=x||x.sourcePrecondition==nil{return false}
 o:=x.sourcePrecondition
 if _,k:=sourceProgramFunctionAppArgs(o.offending);!k{return false}
 return o.self==x&&o.offending==x.offendingNode&&o.reason==x.reason&&sourcePIErrorReasonKnown(o.reason)&&o.cached==x.cached&&o.id=="application.precondition"&&o.text=="Precondition of function "+o.offending.Funcname()+" might not hold."&&sourceVerificationScopeMatches(o.scope,x.Scope())&&sourceProgramListMatches(o.contexts,x.failureContexts)
}
type sourcePredicateInstanceNoAccessOwner struct{self *PredicateInstanceNoAccess;offending ErrorNode;reason ErrorReason;cached bool;scope sourceoption.Option[Member];contexts sourcewriterlist.List[FailureContext]}
func sourceNewPredicateInstanceNoAccess(n ErrorNode,r ErrorReason,cached bool)(*PredicateInstanceNoAccess,bool){
 if !sourcePureFunctionNodeOwned(n)||!sourcePIErrorReasonKnown(r){return nil,false}
 // Original text/id are defs, not eager constructor expressions.
 scope:=sourceoption.None[Member]();contexts:=sourcewriterlist.Nil[FailureContext]()
 x:=NewPredicateInstanceNoAccess(n,r,cached);x.sourceNoAccess=&sourcePredicateInstanceNoAccessOwner{x,n,r,cached,scope,contexts};return x,true
}
func sourcePredicateInstanceNoAccessKnown(x *PredicateInstanceNoAccess)bool{
 if x==nil||x.Self()!=x||x.sourceNoAccess==nil{return false}
 o:=x.sourceNoAccess;return o.self==x&&o.offending==x.offendingNode&&sourcePureFunctionNodeOwned(o.offending)&&o.reason==x.reason&&sourcePIErrorReasonKnown(o.reason)&&o.cached==x.cached&&sourceVerificationScopeMatches(o.scope,x.Scope())&&sourceProgramListMatches(o.contexts,x.failureContexts)
}
