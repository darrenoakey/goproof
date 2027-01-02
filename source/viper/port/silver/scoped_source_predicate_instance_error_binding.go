// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original PredicateInstancePlugin.scala120–122 actual source PF
// witness and selected known verifier error owners.
package silver
func sourcePIKnownAbstractError(e AbstractVerificationError)bool{
 switch x:=e.(type){
 case *Internal:return sourceSiliconInternalKnown(x)
 case *AssertFailed:return sourceAssertFailedKnown(x)
 case *RefuteFailed:return sourceRefuteFailedKnown(x)
 case *PreconditionInAppFalse:return sourcePreconditionErrorKnown(x)
 case *PredicateInstanceNoAccess:return sourcePredicateInstanceNoAccessKnown(x)
 case AbstractTerminationError:_,k:=sourceTerminationVerificationErrorFields(x);return k
 }
 return false
}
