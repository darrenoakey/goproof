// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Silicon interfaces/Verification.scala30–105 selected owners.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/silver")
type sourceSiliconVerificationOwner struct{
 self VerificationResult;base *VerificationResultBase
 previous sourcewritervec.SourceWriterEffectVector[VerificationResult]
 graph sourceoption.Option[*IntraproceduralGraphResult]
 stringKnown bool
}
func sourceSiliconResultBase(v VerificationResult)*VerificationResultBase{switch x:=v.(type){case *Success:if x!=nil{return &x.VerificationResultBase};case *Unreachable:if x!=nil{return &x.VerificationResultBase};case *Failure:if x!=nil{return &x.VerificationResultBase}};return nil}
func sourceSiliconResultFields(v VerificationResult)(*sourceSiliconVerificationOwner,bool){
 b:=sourceSiliconResultBase(v);if b==nil||b.Self()!=v||b.sourceVerification==nil{return nil,false};o:=b.sourceVerification
 if o.self!=v||o.base!=b||!o.previous.Known()||o.previous.Len()!=len(b.previous)||!o.graph.Known()||!o.graph.IsEmpty()||!b.intraproceduralGraphResult.IsEmpty(){return nil,false}
 for i:=0;i<o.previous.Len();i++{if o.previous.At(i)!=b.previous[i]{return nil,false}}
 if f,k:=v.(*Failure);k&&!silver.ScopedSourceSiliconVerifierErrorKnown(f.message){return nil,false};return o,true
}
func sourceSiliconResultInit(v VerificationResult)bool{
 b:=sourceSiliconResultBase(v);if b==nil||b.Self()!=v||b.sourceVerification!=nil{return false}
 previous:=sourcewritervec.EmptySourceVector[VerificationResult]();graph:=sourceoption.None[*IntraproceduralGraphResult]()
 b.previous=previous.Values();b.sourceVerification=&sourceSiliconVerificationOwner{self:v,base:b,previous:previous,graph:graph}
 _,k:=sourceSiliconResultFields(v);return k
}
func sourceNewSiliconSuccess()(*Success,bool){x:=NewSuccess();return x,sourceSiliconResultInit(x)}
func sourceNewSiliconUnreachable()(*Unreachable,bool){x:=NewUnreachable();return x,sourceSiliconResultInit(x)}
func sourceNewSiliconFailure(e silver.VerificationError,continueVerification bool)(*Failure,bool){if !silver.ScopedSourceSiliconVerifierErrorKnown(e){return nil,false};x:=NewFailure(e,continueVerification);return x,sourceSiliconResultInit(x)}
func sourceSiliconResultJoinPrevious(dst VerificationResult,entry VerificationResult)bool{
 d,k:=sourceSiliconResultFields(dst);if !k{return false}
 // Original receiver.previous :+ entry then independent entry.previous
 // before Vector concat; both actual retained source owners.
 appended,k:=sourcewritervec.AppendOne(d.previous,entry);if !k{return false}
 e,k:=sourceSiliconResultFields(entry);if !k{return false}
 r,k:=sourcewritervec.Concat(appended,e.previous);if !k{return false};d.previous=r;d.base.previous=r.Values();return true
}
func sourceSiliconResultCombine(self VerificationResult,other func()(VerificationResult,bool),alwaysWait bool)(VerificationResult,bool){
 if _,k:=sourceSiliconResultFields(self);!k||other==nil{return nil,false}
 if self.ContinueVerification(){
    r,k:=other();if !k{return nil,false};if _,k=sourceSiliconResultFields(r);!k{return nil,false}
    // Original tuple pattern Fatal/Fatal or Fatal/NonFatal and
    // independent r.continueVerification guard; retained identities.
    pair:=&struct{left,right VerificationResult}{self,r}
    _,fatal:=pair.left.(FatalResult);_,otherFatal:=pair.right.(FatalResult);_,otherNonfatal:=pair.right.(NonFatalResult)
    if fatal&&(otherFatal||otherNonfatal)&&pair.right.ContinueVerification(){if !sourceSiliconResultJoinPrevious(self,r){return nil,false};return self,true}
    if !sourceSiliconResultJoinPrevious(r,self){return nil,false};return r,true
 }
 if alwaysWait{if r,k:=other();!k||r==nil{return nil,false}}
 return self,true
}
func sourceSiliconResultAnd(self VerificationResult,other func()(VerificationResult,bool))(VerificationResult,bool){
 if _,k:=sourceSiliconResultFields(self);!k{return nil,false};if _,k:=self.(FatalResult);k{return self,true}
 if other==nil{return nil,false};r,k:=other();if !k{return nil,false};if !sourceSiliconResultJoinPrevious(r,self){return nil,false};return r,true
}
func sourceSiliconFailureString(x *Failure)(string,bool){
 owner,k:=sourceSiliconResultFields(x);if !k{return "",false}
 return x.toString.GetQualified(func()(string,bool){s,k:=silver.ScopedSourceSiliconVerifierErrorReadable(x.message);if !k{return "",false};owner.stringKnown=true;return s,true},func(string)bool{return owner.stringKnown})
}
