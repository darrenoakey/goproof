// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original AbstractError.scope var and DefaultMainVerifier.setErrorScope.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
func sourceVerificationScopeMemberKnown(m Member)bool{
 switch m.(type){case *Function,*Predicate,*Method:default:return false}
 n,k:=m.(Node);return k&&sourcePureFunctionNodeOwned(n)
}
func sourceVerificationScopeMatches(o sourceoption.Option[Member],projection rt.Option[Member])bool{
 if !o.Known(){return false};if o.IsEmpty(){return projection.IsEmpty()}
 if projection.IsEmpty(){return false};m:=o.Get()
 return sourceVerificationScopeMemberKnown(m)&&projection.Get()==m
}
func sourceVerificationScopeSlot(e AbstractVerificationError)(*sourceoption.Option[Member],*AbstractErrorBase,bool){
 if !sourcePIKnownAbstractError(e){return nil,nil,false}
 switch x:=e.(type){
 case *Internal:return &x.sourceSiliconInternal.scope,&x.AbstractErrorBase,true
 case *AssertFailed:return &x.sourceAssertFailed.scope,&x.AbstractErrorBase,true
 case *RefuteFailed:return &x.sourceFailed.scope,&x.AbstractErrorBase,true
 case *PreconditionInAppFalse:return &x.sourcePrecondition.scope,&x.AbstractErrorBase,true
 case *PredicateInstanceNoAccess:return &x.sourceNoAccess.scope,&x.AbstractErrorBase,true
 case *FunctionTerminationError:return &x.sourceError.scope,&x.AbstractErrorBase,true
 case *MethodTerminationError:return &x.sourceError.scope,&x.AbstractErrorBase,true
 case *LoopTerminationError:return &x.sourceError.scope,&x.AbstractErrorBase,true
 }
 return nil,nil,false
}
func ScopedSourceSiliconSetErrorScope(e VerificationError,scope Member)bool{
 x,k:=e.(AbstractVerificationError);if !k||!sourceVerificationScopeMemberKnown(scope){return false}
 slot,base,k:=sourceVerificationScopeSlot(x);if !k{return false}
 // Original assignment RHS fresh Some(scope) each invocation; retain
 // actual cell in existing source owner, independent compatibility view.
 value:=sourceoption.Some(scope)
 *slot=value;base.scope=rt.Some(scope);return true
}
