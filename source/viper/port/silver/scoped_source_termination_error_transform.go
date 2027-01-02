// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Ast.scala248–260 and VerificationError.scala242–248.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceErrorFoldRight(t ErrorTrafo,e AbstractVerificationError)(AbstractVerificationError,bool){
 f,k:=sourceSelectedTrafoFields(t);if !k{return nil,false}
 // Original List.foldRight reverses the complete list before any PF.
 acc:=e
 for rest:=sourcewriterlist.Reverse(f.errors);!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
    pf:=sourcewriterlist.Head(rest)
    matched,k:=pf.isDefinedAt(acc);if !k{return nil,false}
    if matched{acc,k=pf.apply(acc);if !k{return nil,false}}
 }
 return acc,true
}
func sourceReasonFoldRight(t ErrorTrafo,r ErrorReason)(ErrorReason,bool){
 f,k:=sourceSelectedTrafoFields(t);if !k{return nil,false}
 acc:=r
 for rest:=sourcewriterlist.Reverse(f.reasons);!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
    pf:=sourcewriterlist.Head(rest)
    matched,k:=pf.isDefinedAt(acc);if !k{return nil,false}
    if matched{acc,k=pf.apply(acc);if !k{return nil,false}}
 }
 return acc,true
}
func sourceVerificationErrorWithNode(e AbstractVerificationError,n ErrorNode)(AbstractVerificationError,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 switch x:=e.(type){
 case *Internal:if !sourceSiliconInternalKnown(x){return nil,false};return sourceNewSiliconInternal(n,x.reason,x.cached)
 case *RefuteFailed:
    if !sourceRefuteFailedKnown(x){return nil,false}
    o:=x.sourceFailed
    // Original RefuteFailed.withNode ignores transformed parameter.
    return sourceNewRefuteFailed(o.offending,o.reason,o.cached)
 case *AssertFailed:
    if !sourceAssertFailedKnown(x){return nil,false}
    a,k:=n.(*Assert);if !k{return nil,false}
    o:=x.sourceAssertFailed;return sourceNewAssertFailed(a,o.reason,o.cached)
 case *PreconditionInAppFalse:
    if !sourcePreconditionErrorKnown(x){return nil,false}
    f,k:=n.(*FuncApp);if !k{return nil,false};o:=x.sourcePrecondition
    return sourceNewPreconditionError(f,o.reason,o.cached)
 case *PredicateInstanceNoAccess:
    if !sourcePredicateInstanceNoAccessKnown(x){return nil,false};o:=x.sourceNoAccess
    return sourceNewPredicateInstanceNoAccess(n,o.reason,o.cached)
 case AbstractTerminationError:
    o,k:=sourceTerminationVerificationErrorFields(x);if !k{return nil,false}
    // Original TerminationError.withNode intentionally ignores
    // transformed parameter and retains original offending node.
    return sourceNewTerminationVerificationError(o.kind,o.offending,o.reason,o.cached)
 }
 return nil,false
}
func sourceVerificationReasonWithNode(r ErrorReason,n ErrorNode)(ErrorReason,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 switch x:=r.(type){
 case *FeatureUnsupported:if !sourceSiliconUnsupportedKnown(x){return nil,false};return sourceNewSiliconUnsupported(n,x.explanation)
 case *RefutationTrue:
    if !sourceRefutationTrueKnown(x){return nil,false}
    return sourceNewRefutationTrue(n,x.sourceTrue.format)
 case *AssertionFalse:
    if !sourceAssertionFalseKnown(x){return nil,false}
    e,k:=n.(Exp);if !k{return nil,false};return sourceNewAssertionFalse(e)
 case *InsufficientPermission:
    if !sourceInsufficientPermissionKnown(x){return nil,false}
    loc,k:=n.(LocationAccess);if !k{return nil,false};return sourceNewInsufficientPermission(loc)
 case TerminationErrorReason:
    o,k:=sourceTerminationReasonOwnerOf(x);if !k{return nil,false}
    return sourceNewTerminationReason(o.kind,n)
 }
 return nil,false
}
func sourceTransformVerificationError(receiver ErrorNode,e AbstractVerificationError)(AbstractVerificationError,bool){
 if !sourcePureFunctionNodeOwned(receiver){return nil,false}
 // Original errT.eTransformations.foldRight then independent
 // original private lazy node transformation of newError.offendingNode.
 transformed,k:=sourceErrorFoldRight(receiver.ErrT(),e);if !k{return nil,false}
 node,k:=sourceBackTrafoRepeat(receiver,transformed.OffendingNode());if !k{return nil,false}
 return sourceVerificationErrorWithNode(transformed,node)
}
func sourceTransformVerificationReason(receiver ErrorNode,r ErrorReason)(ErrorReason,bool){
 if !sourcePureFunctionNodeOwned(receiver){return nil,false}
 transformed,k:=sourceReasonFoldRight(receiver.ErrT(),r);if !k{return nil,false}
 node,k:=sourceBackTrafoRepeat(receiver,transformed.OffendingNode());if !k{return nil,false}
 return sourceVerificationReasonWithNode(transformed,node)
}
func sourceVerificationErrorWithReason(e AbstractVerificationError,r ErrorReason)(AbstractVerificationError,bool){
 switch x:=e.(type){
 case *Internal:if !sourceSiliconInternalKnown(x){return nil,false};return sourceNewSiliconInternal(x.offendingNode,r,x.cached)
 case *RefuteFailed:
    if !sourceRefuteFailedKnown(x){return nil,false}
    reason,k:=r.(*RefutationTrue);if !k{return nil,false};o:=x.sourceFailed
    return sourceNewRefuteFailed(o.offending,reason,o.cached)
 case *AssertFailed:
    if !sourceAssertFailedKnown(x){return nil,false}
    o:=x.sourceAssertFailed;return sourceNewAssertFailed(o.offending,r,o.cached)
 case *PreconditionInAppFalse:
    if !sourcePreconditionErrorKnown(x){return nil,false};o:=x.sourcePrecondition
    return sourceNewPreconditionError(o.offending,r,o.cached)
 case *PredicateInstanceNoAccess:
    if !sourcePredicateInstanceNoAccessKnown(x){return nil,false};o:=x.sourceNoAccess
    // Original PredicateInstanceNoAccess.withReason deliberately
    // ignores parameter and keeps original stored reason.
    return sourceNewPredicateInstanceNoAccess(o.offending,o.reason,o.cached)
 case AbstractTerminationError:
    o,k:=sourceTerminationVerificationErrorFields(x);if !k{return nil,false}
    return sourceNewTerminationVerificationError(o.kind,o.offending,r,o.cached)
 }
 return nil,false
}
func sourceVerificationContexts(e AbstractVerificationError)(sourcewriterlist.List[FailureContext],bool){
 var no sourcewriterlist.List[FailureContext]
 switch x:=e.(type){
 case *Internal:if !sourceSiliconInternalKnown(x){return no,false};return x.sourceSiliconInternal.contexts,true
 case *RefuteFailed:if !sourceRefuteFailedKnown(x){return no,false};return x.sourceFailed.contexts,true
 case *AssertFailed:if !sourceAssertFailedKnown(x){return no,false};return x.sourceAssertFailed.contexts,true
 case *PreconditionInAppFalse:if !sourcePreconditionErrorKnown(x){return no,false};return x.sourcePrecondition.contexts,true
 case *PredicateInstanceNoAccess:if !sourcePredicateInstanceNoAccessKnown(x){return no,false};return x.sourceNoAccess.contexts,true
 case AbstractTerminationError:o,k:=sourceTerminationVerificationErrorFields(x);if !k{return no,false};return o.contexts,true
 }
 return no,false
}
func sourceVerificationSetContexts(e AbstractVerificationError,contexts sourcewriterlist.List[FailureContext])bool{
 if !contexts.Known(){return false}
 if !contexts.IsEmpty(){
  x,k:=e.(*AssertFailed);return k&&ScopedSourceSiliconSetAssertFailureContexts(x,contexts)
 } // selected other errors actual empty only
 switch x:=e.(type){
 case *Internal:if !sourceSiliconInternalKnown(x){return false};x.failureContexts=contexts.Values();x.sourceSiliconInternal.contexts=contexts;return sourceSiliconInternalKnown(x)
 case *RefuteFailed:
    if !sourceRefuteFailedKnown(x){return false};x.failureContexts=contexts.Values();x.sourceFailed.contexts=contexts;return sourceRefuteFailedKnown(x)
 case *AssertFailed:
    if !sourceAssertFailedKnown(x){return false}
    x.failureContexts=contexts.Values();x.sourceAssertFailed.contexts=contexts
    return sourceAssertFailedKnown(x)
 case *PreconditionInAppFalse:
    if !sourcePreconditionErrorKnown(x){return false};x.failureContexts=contexts.Values();x.sourcePrecondition.contexts=contexts;return sourcePreconditionErrorKnown(x)
 case *PredicateInstanceNoAccess:
    if !sourcePredicateInstanceNoAccessKnown(x){return false};x.failureContexts=contexts.Values();x.sourceNoAccess.contexts=contexts;return sourcePredicateInstanceNoAccessKnown(x)
 case *FunctionTerminationError:
    if _,k:=sourceTerminationVerificationErrorFields(x);!k{return false};x.failureContexts=contexts.Values();x.sourceError.contexts=contexts
 case *MethodTerminationError:
    if _,k:=sourceTerminationVerificationErrorFields(x);!k{return false};x.failureContexts=contexts.Values();x.sourceError.contexts=contexts
 case *LoopTerminationError:
    if _,k:=sourceTerminationVerificationErrorFields(x);!k{return false};x.failureContexts=contexts.Values();x.sourceError.contexts=contexts
 default:return false
 }
 _,k:=sourceTerminationVerificationErrorFields(e.(AbstractTerminationError));return k
}
func sourceTransformedAssertFailed(x *AssertFailed)(AbstractVerificationError,bool){
 if !sourceAssertFailedKnown(x){return nil,false}
 return sourceTransformedSelectedError(x)
}
func sourceTransformedSelectedError(x AbstractVerificationError)(AbstractVerificationError,bool){
 if !sourcePIKnownAbstractError(x){return nil,false}
 // Original offendingNode.transformError(this), then independent
 // errorT.reason.offendingNode receiver and repeated errorT.reason.
 receiver:=x.OffendingNode()
 errorT,k:=sourceTransformVerificationError(receiver,x);if !k{return nil,false}
 reasonReceiver:=errorT.Reason().OffendingNode()
 reasonT,k:=sourceTransformVerificationReason(reasonReceiver,errorT.Reason());if !k{return nil,false}
 res,k:=sourceVerificationErrorWithReason(errorT,reasonT);if !k{return nil,false}
 // Original res.failureContexts = this.failureContexts, retain exact
 // actual source List (selected source empty only), then res.
 contexts,k:=sourceVerificationContexts(x);if !k||!sourceVerificationSetContexts(res,contexts){return nil,false}
 return res,true
}
