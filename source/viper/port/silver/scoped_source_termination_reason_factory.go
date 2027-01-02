// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ErrorTrafoFactory.scala27–49 actual reason PF factories.
package silver
type sourceReasonFactoryOwner struct{self *ReasonTrafoFactory;offending ErrorNode}
func sourceNewReasonTrafoFactory(offending ErrorNode)(*ReasonTrafoFactory,bool){
 if !sourcePureFunctionNodeOwned(offending){return nil,false}
 x:=NewReasonTrafoFactory(offending);x.sourceFactory=&sourceReasonFactoryOwner{x,offending};return x,true
}
func sourceReasonFactoryFields(x *ReasonTrafoFactory)(*sourceReasonFactoryOwner,bool){
 if x==nil||x.sourceFactory==nil{return nil,false};o:=x.sourceFactory
 return o,o.self==x&&o.offending==x.offendingNode&&sourcePureFunctionNodeOwned(o.offending)
}
func sourceReasonFactoryGenerate(x *ReasonTrafoFactory,offending ErrorNode,kind uint8)(*ReTrafo,bool){
 if _,k:=sourceReasonFactoryFields(x);!k||!sourcePureFunctionNodeOwned(offending)||kind<1||kind>5{return nil,false}
 // Original fresh partial function case AssertionFalse(_) then
 // fresh ReTrafo. Neither reason callback is evaluated during ctor.
 defined:=func(r ErrorReason)(bool,bool){
   if a,k:=r.(*AssertionFalse);k{return true,sourceAssertionFalseKnown(a)}
   if t,k:=r.(TerminationErrorReason);k{_,known:=sourceTerminationReasonOwnerOf(t);return false,known}
   return false,false
 }
 apply:=func(r ErrorReason)(ErrorReason,bool){
   a,k:=r.(*AssertionFalse);if !k||!sourceAssertionFalseKnown(a){return nil,false}
   return sourceNewTerminationReason(kind,offending)
 }
 pf,k:=newSourceReasonPF(defined,apply);if !k{return nil,false}
 return sourceNewReTrafo(pf)
}
