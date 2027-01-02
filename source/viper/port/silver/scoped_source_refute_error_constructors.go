// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original RefuteErrors.scala17–36 and inherited VerificationError.
// Actual source Node.toString callback mandatory; physical formatter held.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceRefutationTrueOwner struct{self *RefutationTrue;offending ErrorNode;message string;format sourceRefuteNodeString}
type sourceRefuteFailedOwner struct{
 self *RefuteFailed;offending *Refute;reason *RefutationTrue;cached bool;text string
 scope sourceoption.Option[Member]
 contexts sourcewriterlist.List[FailureContext]
}
type sourceRefuteNodeString func(ErrorNode)(string,bool)
func sourceNewRefutationTrue(node ErrorNode,format sourceRefuteNodeString)(*RefutationTrue,bool){
 if !sourcePureFunctionNodeOwned(node)||format==nil{return nil,false}
 // Original constructor primary offendingNode and eager id before
 // actual Scala interpolation invokes the source node string callback.
 x:=&RefutationTrue{offendingNode:node};x.InitSelf(x)
 value,k:=format(node);if !k{return nil,false}
 if _,k:=SourceCauseStringEqual(value,value);!k{return nil,false}
 x.readableMessage="Assertion "+value+" definitely holds."
 x.sourceTrue=&sourceRefutationTrueOwner{x,node,x.readableMessage,format}
 return x,true
}
func sourceRefutationTrueKnown(x *RefutationTrue)bool{
 if x==nil||x.sourceTrue==nil||x.Self()!=x{return false}
 o:=x.sourceTrue
 return o.self==x&&o.offending==x.offendingNode&&sourcePureFunctionNodeOwned(o.offending)&&o.message==x.readableMessage&&o.format!=nil
}
func sourceNewRefuteFailed(node *Refute,reason *RefutationTrue,cached bool)(*RefuteFailed,bool){
 fields,k:=sourceRefuteFields(node);if !k||!sourceRefutationTrueKnown(reason){return nil,false}
 // Original inherited AbstractError/VerificationError eager fields,
 // cached false trait initialization before scope None and contexts Nil.
 scope:=sourceoption.None[Member]();contexts:=sourcewriterlist.Nil[FailureContext]()
 x:=&RefuteFailed{offendingNode:node,reason:reason,cached:cached};x.InitSelf(x)
 smoke:=false
 if _,ok:=fields.exp.(*FalseLit);ok{
   opt,k:=sourcePluginUniqueInfo[*SmokeDetectionInfo](node.Info(),make(map[*ConsInfo]bool));if !k{return nil,false}
   smoke=opt.IsDefined()
 }
 if smoke{x.text="Smoke detection: False could be proven here (which should never hold)."}else{x.text="Refute holds in all cases or could not be reached (e.g. see Silicon `numberOfErrorsToReport`)."}
 x.sourceFailed=&sourceRefuteFailedOwner{x,node,reason,cached,x.text,scope,contexts}
 return x,true
}
func sourceRefuteFailedKnown(x *RefuteFailed)bool{
 if x==nil||x.sourceFailed==nil||x.Self()!=x{return false}
 o:=x.sourceFailed
 _,k:=sourceRefuteFields(o.offending)
 return k&&o.self==x&&o.offending==x.offendingNode&&o.reason==x.reason&&sourceRefutationTrueKnown(o.reason)&&o.cached==x.cached&&o.text==x.text&&sourceVerificationScopeMatches(o.scope,x.Scope())&&sourceProgramListMatches(o.contexts,x.failureContexts)
}
func sourceNewMissingRefuteError(node *Refute,format sourceRefuteNodeString)(AbstractError,bool){
 fields,k:=sourceRefuteFields(node);if !k{return nil,false}
 expression,ok:=fields.exp.(ErrorNode);if !ok{return nil,false}
 reason,k:=sourceNewRefutationTrue(expression,format);if !k{return nil,false}
 return sourceNewRefuteFailed(node,reason,false)
}
