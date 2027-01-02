// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original VerificationError.scala201–223,517–518 selected unapplied
// PredicateNotWellformed partial error closure and fresh anonymous owner.
package silver

type sourcePredicatePartialOwner struct{
 self *partialVerificationErrorImpl
 base *PartialVerificationErrorBase
 predicate *Predicate
 apply func(*Predicate,ErrorReason)(VerificationError,bool)
}
func ScopedSourcePredicatePartialKnown(v PartialVerificationError)bool{
 x,k:=v.(*partialVerificationErrorImpl);if !k||x==nil||x.Self()!=x||x.sourcePredicatePartial==nil{return false}
 o:=x.sourcePredicatePartial
 return o.self==x&&o.base==&x.PartialVerificationErrorBase&&o.predicate!=nil&&ScopedSourceSiliconInitialStateMemberKnown(o.predicate)&&o.apply!=nil&&x.f==nil
}
func(b *PartialVerificationErrorBase)requireOrdinaryPredicatePartial(){if b.sourcePredicatePartial!=nil||b.sourceAssertPartial!=nil||b.sourceFunctionPartial!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source partial verification application/format held"})}}
func ScopedSourceNewPredicateNotWellformedPartial(predicate *Predicate,errorsModule,partialModule,anonymousClass func()bool,apply func(*Predicate,ErrorReason)(VerificationError,bool))(PartialVerificationError,bool){
 if predicate==nil||!ScopedSourceSiliconInitialStateMemberKnown(predicate)||errorsModule==nil||partialModule==nil||anonymousClass==nil||apply==nil||!errorsModule()||!partialModule(){return nil,false}
 // Actual closure captures offendingNode after the partial companion
 // receiver; no ErrorReason or default cached argument is evaluated.
 captured:=&sourcePredicatePartialOwner{predicate:predicate,apply:apply}
 if !anonymousClass(){return nil,false}
 x:=&partialVerificationErrorImpl{};x.InitSelf(x)
 captured.self=x;captured.base=&x.PartialVerificationErrorBase;x.sourcePredicatePartial=captured
 return x,ScopedSourcePredicatePartialKnown(x)
}
