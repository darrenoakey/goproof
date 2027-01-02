// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original VerificationError.scala398–407,621–627 selected source
// case-class owners for backend AssertionFalse / AssertFailed.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceAssertionFalseOwner struct{self *AssertionFalse;offending Exp}
type sourceAssertFailedOwner struct{
 self *AssertFailed;offending *Assert;reason ErrorReason;cached bool
 scope sourceoption.Option[Member]
 contexts sourcewriterlist.List[FailureContext]
}
func sourceNewAssertionFalse(e Exp)(*AssertionFalse,bool){
 if !sourcePureFunctionNodeOwned(e){return nil,false}
 // Original readableMessage is def, not constructor demand.
 x:=NewAssertionFalse(e);x.sourceAssertionFalse=&sourceAssertionFalseOwner{x,e};return x,true
}
func sourceAssertionFalseKnown(x *AssertionFalse)bool{
 if x==nil||x.sourceAssertionFalse==nil||x.Self()!=x{return false}
 o:=x.sourceAssertionFalse
 return o.self==x&&o.offending==x.offendingNode&&sourcePureFunctionNodeOwned(o.offending)
}
func sourceNewAssertFailed(a *Assert,r ErrorReason,cached bool)(*AssertFailed,bool){
 if !sourcePureFunctionNodeOwned(a)||!sourcePIErrorReasonKnown(r){return nil,false}
 scope:=sourceoption.None[Member]();contexts:=sourcewriterlist.Nil[FailureContext]()
 x:=NewAssertFailed(a,r,cached);x.sourceAssertFailed=&sourceAssertFailedOwner{x,a,r,cached,scope,contexts};return x,true
}
func sourceAssertFailedKnown(x *AssertFailed)bool{
 if x==nil||x.sourceAssertFailed==nil||x.Self()!=x{return false}
 o:=x.sourceAssertFailed
 return o.self==x&&o.offending==x.offendingNode&&sourcePureFunctionNodeOwned(o.offending)&&o.reason==x.reason&&sourcePIErrorReasonKnown(o.reason)&&o.cached==x.cached&&sourceVerificationScopeMatches(o.scope,x.Scope())&&sourceProgramListMatches(o.contexts,x.failureContexts)
}

// Original ErrorMessage.isExpected first actual offendingNode followed
// by Infoed getter, then actual FailureExpectedInfo ClassTag and
// retained source getUniqueInfo Option. No unqualified native fallback.
func ScopedSourceSiliconAssertExpected(x *AssertFailed,classTag func()bool)(bool,bool){
 if !sourceAssertFailedKnown(x)||classTag==nil{return false,false}
 offending:=x.OffendingNode()
 i,k:=offending.(Infoed);if !k{return false,true}
 info:=i.Info();if !classTag(){return false,false}
 expected,k:=sourcePluginUniqueInfo[FailureExpectedInfo](info,make(map[*ConsInfo]bool))
 if !k||!expected.Known(){return false,false}
 return expected.IsDefined(),true
}
