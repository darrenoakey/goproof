// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func ScopedSourceSiliconVerifierErrorKnown(e VerificationError)bool{x,k:=e.(AbstractVerificationError);return k&&sourcePIKnownAbstractError(x)}
func ScopedSourceSiliconVerifierErrorReadable(e VerificationError)(string,bool){x,k:=e.(AbstractVerificationError);if !k{return "",false};return sourceVerificationReadable(x)}
func ScopedSourceSiliconVerifierErrorReadable2(e VerificationError,withID,withPosition bool)(string,bool){x,k:=e.(AbstractVerificationError);if !k{return "",false};return sourceVerificationReadable2(x,withID,withPosition)}
func ScopedSourceSiliconVerifierErrorTransformed(e VerificationError)(AbstractError,bool){x,k:=e.(AbstractVerificationError);if !k{return nil,false};return sourceTransformedSelectedError(x)}
func ScopedSourceSiliconFailureErrors(errors sourcewriterlist.List[AbstractError])(*Failure,bool){
 if !errors.Known()||!sourcewriterlist.Forall(errors,func(e AbstractError)bool{switch x:=e.(type){case AbstractVerificationError:return sourcePIKnownAbstractError(x);case *ConsistencyError:return sourceConsistencyErrorKnown(x)};return false}){return nil,false}
 return sourceNewVerificationFailure(errors)
}
