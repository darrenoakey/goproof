// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original VerificationResult.scala31–36 Failure.toString.
package silver
import("strings";"gobra-direct/viper/deps/sourcewriterlist")
func sourceVerificationFailureString(f *Failure)(string,bool){
 errors,k:=ScopedSourceVerificationFailureErrors(f);if !k{return "",false}
 // Original size demanded before independent map; formatting every
 // error completes before mkString.
 count,k:=sourcePositionInt(errors.Len());if !k{return "",false}
 prefix:="Verification failed with "+count+" errors:\n  "
 mapped,k:=sourcewriterlist.MapQualified(errors,func(e AbstractError)(string,bool){
    switch x:=e.(type){
    case AbstractVerificationError:if !sourcePIKnownAbstractError(x){return "",false}
    case *ParseError,*ParseWarning,*TypecheckerError,*TypecheckerWarning:
      if _,k:=sourceDiagnosticReportFields(e);!k{return "",false}
    case *ConsistencyError:if !sourceConsistencyErrorKnown(x){return "",false}
    case *TimeoutOccurred:if !sourceTimeoutErrorKnown(x){return "",false}
    case *AbortedExceptionally:if !sourceAbortedErrorKnown(x){return "",false}
    default:return "",false
    }
    id:=e.FullId()
    msg,k:=sourceActualErrorReadable(e);if !k{return "",false}
    return "["+id+"] "+msg,true
 });if !k{return "",false}
 // Original List.mkString separator: Nil knownSize==0, no builder;
 // positive List complete ordered append each String before result.
 if mapped.IsEmpty(){return prefix,true}
 var out strings.Builder
 first:=true
 mapped.Each(func(s string){if !first{out.WriteString("\n  ")};first=false;out.WriteString(s)})
 return prefix+out.String(),true
}
