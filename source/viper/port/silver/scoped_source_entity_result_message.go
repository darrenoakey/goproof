// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Message.scala VerificationResultMessage.apply(entity), and
// EntitySuccessMessage/EntityFailureMessage primary/default fields.
package silver
type sourceEntityResultOwner struct{
 self VerificationResultMessage
 entity Entity
 verifier string
 time Time
 result VerificationResult
}
type ScopedSourceEntityResultDemand struct{
 self *ScopedSourceEntityResultDemand
 successDefault, failureDefault func()bool
 successConstruct, failureConstruct func()bool
 used bool
}
func ScopedSourceEntityResultModule(module,successDefault,failureDefault,successConstruct,failureConstruct func()bool)(*ScopedSourceEntityResultDemand,bool){
 if module==nil||successDefault==nil||failureDefault==nil||successConstruct==nil||failureConstruct==nil||!module(){return nil,false}
 t:=&ScopedSourceEntityResultDemand{successDefault:successDefault,failureDefault:failureDefault,successConstruct:successConstruct,failureConstruct:failureConstruct};t.self=t;return t,true
}
func ScopedSourceEntityResultApply(t *ScopedSourceEntityResultDemand,verifier string,entity Entity,elapsed Time,result VerificationResult)(VerificationResultMessage,bool){
 if t==nil||t.self!=t||t.used||verifier!="silicon"||!ScopedSourceSiliconInitialStateMemberKnown(entity)||!sourceFrontendVerificationResultKnown(result){return nil,false};t.used=true
 switch x:=result.(type){
 case *SuccessT:
  if x!=Success||!t.successDefault()||!t.successConstruct(){return nil,false}
  r:=&EntitySuccessMessage{verifier:verifier,concerning:entity,verificationTime:elapsed,result:Success}
  r.sourceEntityResult=&sourceEntityResultOwner{r,entity,verifier,elapsed,result};return r,true
 case *Failure:
  if !t.failureDefault()||!t.failureConstruct(){return nil,false}
  r:=&EntityFailureMessage{verifier:verifier,concerning:entity,verificationTime:elapsed,result:x}
  r.sourceEntityResult=&sourceEntityResultOwner{r,entity,verifier,elapsed,result};return r,true
 }
 return nil,false
}
func sourceEntityResultKnown(o *sourceEntityResultOwner,self VerificationResultMessage,entity Entity,verifier string,time Time,result VerificationResult,cached bool)bool{
 return o!=nil&&o.self==self&&o.entity==entity&&o.verifier==verifier&&o.time==time&&o.result==result&&!cached&&ScopedSourceSiliconInitialStateMemberKnown(entity)&&sourceFrontendVerificationResultKnown(result)
}
func(m *EntitySuccessMessage)requireSourceEntityResult(){if m.sourceEntityResult!=nil&&!sourceEntityResultKnown(m.sourceEntityResult,m,m.concerning,m.verifier,m.verificationTime,m.result,m.cached){panic(SourceAnnotationInfoUnavailable{Stage:"source EntitySuccessMessage invalid owner"})}}
func(m *EntityFailureMessage)requireSourceEntityResult(){if m.sourceEntityResult!=nil&&!sourceEntityResultKnown(m.sourceEntityResult,m,m.concerning,m.verifier,m.verificationTime,m.result,m.cached){panic(SourceAnnotationInfoUnavailable{Stage:"source EntityFailureMessage invalid owner"})}}
func(m *EntitySuccessMessage)requireOrdinaryEntityResult(){if m.sourceEntityResult!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source EntitySuccessMessage native product/format held"})}}
func(m *EntityFailureMessage)requireOrdinaryEntityResult(){if m.sourceEntityResult!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source EntityFailureMessage native product/format held"})}}

// Raw compatibility constructors must not discard an actual source marker.
func sourceEntityResultNativeGuard(entity Entity,failure *Failure){
 marked:=failure!=nil&&failure.sourceFailure!=nil
 switch x:=entity.(type){
 case *Function:marked=marked||x!=nil&&(x.sourcePureFunction!=nil||x.sourceGlobalFunction!=nil||x.sourceLibraryFunction!=nil||x.sourceParsedFunctionSignature!=nil||x.sourcePIMixedFunction!=nil)
 case *Predicate:marked=marked||x!=nil&&(x.sourcePredicate!=nil||x.sourceParsedPredicate!=nil)
 case *Method:marked=marked||x!=nil&&(x.sourceOutlineVectors!=nil||x.sourceDefaultMethod!=nil||x.sourceLibraryMethod!=nil||x.sourceParsedMethod!=nil||x.sourceTerminationMethod!=nil)
 }
 if marked{panic(SourceAnnotationInfoUnavailable{Stage:"source entity result native constructor held"})}
}
