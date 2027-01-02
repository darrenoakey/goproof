// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original VerificationError.scala268–274/605–609 selected Silicon
// consistency Internal and FeatureUnsupported actual source owners.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceSiliconUnsupportedOwner struct{self *FeatureUnsupported;offending Exp;explanation,id string}
type sourceSiliconInternalOwner struct{self *Internal;offending ErrorNode;reason ErrorReason;cached bool;scope sourceoption.Option[Member];contexts sourcewriterlist.List[FailureContext];id,text string}
func sourceNewSiliconUnsupported(n ErrorNode,explanation string)(*FeatureUnsupported,bool){
 e,k:=n.(Exp);if !k||!sourcePureFunctionNodeOwned(e){return nil,false};if _,k:=SourceCauseStringEqual(explanation,explanation);!k{return nil,false}
 x:=NewFeatureUnsupported(e,explanation);x.sourceSiliconUnsupported=&sourceSiliconUnsupportedOwner{x,e,explanation,"feature.unsupported"};return x,true
}
func sourceSiliconUnsupportedKnown(x *FeatureUnsupported)bool{
 if x==nil||x.Self()!=x||x.sourceSiliconUnsupported==nil{return false};o:=x.sourceSiliconUnsupported
 return o.self==x&&o.offending==x.offendingNode&&sourcePureFunctionNodeOwned(o.offending)&&o.explanation==x.explanation&&o.id=="feature.unsupported"
}
func sourceSiliconUnsupportedReadable(x *FeatureUnsupported)(string,bool){
 if !sourceSiliconUnsupportedKnown(x){return "",false};o:=x.sourceSiliconUnsupported
 msg,k:=sourceTerminationExpString(o.offending);if !k{return "",false};return msg+" is not supported. "+o.explanation,true
}
func sourceNewSiliconInternal(n ErrorNode,r ErrorReason,cached bool)(*Internal,bool){
 if !sourcePureFunctionNodeOwned(n)||!sourcePIErrorReasonKnown(r){return nil,false}
 scope:=sourceoption.None[Member]();contexts:=sourcewriterlist.Nil[FailureContext]()
 x:=NewInternal(n,r,cached);x.sourceSiliconInternal=&sourceSiliconInternalOwner{x,n,r,cached,scope,contexts,"internal","An internal error occurred."};return x,true
}
func sourceSiliconInternalKnown(x *Internal)bool{
 if x==nil||x.Self()!=x||x.sourceSiliconInternal==nil{return false};o:=x.sourceSiliconInternal
 return o.self==x&&o.offending==x.offendingNode&&sourcePureFunctionNodeOwned(o.offending)&&o.reason==x.reason&&sourcePIErrorReasonKnown(o.reason)&&o.cached==x.cached&&sourceVerificationScopeMatches(o.scope,x.Scope())&&sourceProgramListMatches(o.contexts,x.failureContexts)&&o.id=="internal"&&o.text=="An internal error occurred."
}
