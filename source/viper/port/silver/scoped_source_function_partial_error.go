// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// VerificationError.scala201–223,498–507 original selected unapplied
// FunctionNotWellformed closure and fresh anonymous Partial owner.
package silver
type sourceFunctionPartialOwner struct{
 self *partialVerificationErrorImpl
 base *PartialVerificationErrorBase
 function *Function
 apply func(*Function,ErrorReason)(VerificationError,bool)
}
func ScopedSourceFunctionPartialKnown(v PartialVerificationError)bool{
 x,k:=v.(*partialVerificationErrorImpl);if !k||x==nil||x.Self()!=x||x.sourceFunctionPartial==nil||x.sourceAssertPartial!=nil||x.sourcePredicatePartial!=nil{return false}
 o:=x.sourceFunctionPartial
 return o.self==x&&o.base==&x.PartialVerificationErrorBase&&o.function!=nil&&ScopedSourceSiliconInitialStateMemberKnown(o.function)&&o.apply!=nil&&x.f==nil
}
func ScopedSourceNewFunctionNotWellformedPartial(f *Function,errorsModule,partialModule,anonymousClass func()bool,apply func(*Function,ErrorReason)(VerificationError,bool))(PartialVerificationError,bool){
 if f==nil||!ScopedSourceSiliconInitialStateMemberKnown(f)||errorsModule==nil||partialModule==nil||anonymousClass==nil||apply==nil||!errorsModule()||!partialModule(){return nil,false}
 // Original PartialVerificationError receiver before creation of the
 // lambda; no original reason/default cached argument is yet evaluated.
 captured:=&sourceFunctionPartialOwner{function:f,apply:apply}
 if !anonymousClass(){return nil,false}
 x:=&partialVerificationErrorImpl{};x.InitSelf(x)
 captured.self=x;captured.base=&x.PartialVerificationErrorBase;x.sourceFunctionPartial=captured
 return x,ScopedSourceFunctionPartialKnown(x)
}
