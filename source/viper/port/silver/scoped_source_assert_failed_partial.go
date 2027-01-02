// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// VerificationError.scala201–223,398–407,621–627 actual selected
// errors.AssertFailed(offendingNode) closure and later dueTo.
package silver
type sourceAssertPartialOwner struct{
 self *partialVerificationErrorImpl;base *PartialVerificationErrorBase
 statement *Assert
 applyModule,cachedDefault,class func()bool
}
func ScopedSourceAssertFailedPartialKnown(v PartialVerificationError)bool{
 x,k:=v.(*partialVerificationErrorImpl);if !k||x==nil||x.Self()!=x||x.sourceAssertPartial==nil||x.sourcePredicatePartial!=nil{return false}
 o:=x.sourceAssertPartial
 return o.self==x&&o.base==&x.PartialVerificationErrorBase&&sourcePureFunctionNodeOwned(o.statement)&&o.applyModule!=nil&&o.cachedDefault!=nil&&o.class!=nil&&x.f==nil
}
// Original outer errors module is demanded by caller before its
// argument occurrence. PartialVerificationError module and fresh
// anonymous class demand here; closure captured, not applied.
func ScopedSourceNewAssertFailedPartial(stmt *Assert,partialModule,anonymousClass,applyModule,cachedDefault,class func()bool)(PartialVerificationError,bool){
 if !sourcePureFunctionNodeOwned(stmt)||partialModule==nil||anonymousClass==nil||applyModule==nil||cachedDefault==nil||class==nil||!partialModule(){return nil,false}
 captured:=&sourceAssertPartialOwner{statement:stmt,applyModule:applyModule,cachedDefault:cachedDefault,class:class}
 if !anonymousClass(){return nil,false}
 x:=&partialVerificationErrorImpl{};x.InitSelf(x);captured.self=x;captured.base=&x.PartialVerificationErrorBase;x.sourceAssertPartial=captured
 return x,ScopedSourceAssertFailedPartialKnown(x)
}
func ScopedSourceAssertFailedPartialDueTo(v PartialVerificationError,reason *AssertionFalse)(*AssertFailed,bool){
 if !ScopedSourceAssertFailedPartialKnown(v)||!sourceAssertionFalseKnown(reason){return nil,false}
 o:=v.(*partialVerificationErrorImpl).sourceAssertPartial
 // Original f(reason) closure actual AssertFailed companion before
 // retained offendingNode and reason, omitted cached default false
 // then fresh case constructor.
 if !o.applyModule()||!o.cachedDefault()||!o.class(){return nil,false}
 return sourceNewAssertFailed(o.statement,reason,false)
}
func ScopedSourceNewAssertionFalse(e Exp,module,class func()bool)(*AssertionFalse,bool){
 if module==nil||class==nil||!module()||!class(){return nil,false}
 return sourceNewAssertionFalse(e)
}
