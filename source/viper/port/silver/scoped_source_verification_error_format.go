// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original VerificationError.scala155–174,234–254,621–625,665–670.
package silver
import("strings";"gobra-direct/viper/deps/sourcewriterlist")
func sourceVerificationReasonReadable(r ErrorReason)(string,bool){
 switch x:=r.(type){
 case *FeatureUnsupported:return sourceSiliconUnsupportedReadable(x)
 case *AssertionFalse:
    if !sourceAssertionFalseKnown(x){return "",false}
    s,k:=sourceTerminationExpString(x.sourceAssertionFalse.offending);if !k{return "",false};return "Assertion "+s+" might not hold.",true
 case *InsufficientPermission:
    if !sourceInsufficientPermissionKnown(x){return "",false}
    s,k:=sourceTerminationExpString(x.sourcePermissionError.offending);if !k{return "",false};return "There might be insufficient permission to access "+s,true
 case *RefutationTrue:
    if !sourceRefutationTrueKnown(x){return "",false};return x.sourceTrue.message,true
 case TerminationErrorReason:o,k:=sourceTerminationReasonOwnerOf(x);if !k{return "",false};return o.message,true
 }
 return "",false
}
func sourceVerificationReadable2(e AbstractVerificationError,withID,withPosition bool)(string,bool){
 if !sourcePIKnownAbstractError(e){return "",false}
 // Original idStr, then posStr, before text and reason interpolation.
 idStr,posStr:="", ""
 if withID{idStr="["+e.FullId()+"] "}
 if withPosition{
    pos,k:=sourceDiagnosticPositionString(e.Pos());if !k{return "",false};posStr=" ("+pos+")"
 }
 text:=e.Text()
 reason,k:=sourceVerificationReasonReadable(e.Reason());if !k{return "",false}
 return idStr+text+" "+reason+posStr,true
}
func sourceVerificationReadable(e AbstractVerificationError)(string,bool){
 msg,k:=sourceVerificationReadable2(e,false,true);if !k{return "",false}
 contexts,k:=sourceVerificationContexts(e);if !k{return "",false}
 if contexts.IsEmpty(){return msg,true}
 if _,k:=e.(*AssertFailed);!k{return "",false}
 // Original independent contexts getter, strict List.map String before
 // actual inner mkString separator iterator and final concatenation.
 contexts,k=sourceVerificationContexts(e);if !k||!sourceSiliconFailureContextsKnown(contexts){return "",false}
 text,k:=sourcewriterlist.MapQualified(contexts,func(c FailureContext)(string,bool){if !sourceSiliconEmptyFailureContextKnown(c){return "",false};return c.String(),true});if !k{return "",false}
 var builder strings.Builder
 it,k:=sourcewriterlist.NewSourceListIterator(text);if !k{return "",false}
 more,k:=it.HasNext();if !k||!more{return "",false}
 first,k:=it.Next();if !k{return "",false};builder.WriteString(first)
 for{more,k=it.HasNext();if !k{return "",false};if !more{break};builder.WriteString("\n");v,k:=it.Next();if !k{return "",false};builder.WriteString(v)}
 return msg+"\n"+builder.String(),true
}
func sourceVerificationErrorString(e AbstractVerificationError)(string,bool){
 s,k:=sourceVerificationReadable2(e,true,true);if !k{return "",false}
 if e.Cached(){s+=" - cached"}
 return s,true
}
func sourceVerificationLoggable(e AbstractVerificationError)(string,bool){
 if !sourcePIKnownAbstractError(e){return "",false}
 id:=e.FullId();pos,k:=sourceDiagnosticPositionString(e.Pos());if !k{return "",false}
 s:=id+"-"+pos;if e.Cached(){s+="-cached"};return s,true
}
func sourceConsistencyReadable(e *ConsistencyError)(string,bool){
 if !sourceConsistencyErrorKnown(e){return "",false}
 message:=e.Message();pos,k:=sourceDiagnosticPositionString(e.Pos());if !k{return "",false};return "Consistency error: "+message+" ("+pos+")",true
}
func sourceActualErrorReadable(e AbstractError)(string,bool){
 switch x:=e.(type){
 case AbstractVerificationError:return sourceVerificationReadable(x)
 case *ConsistencyError:return sourceConsistencyReadable(x)
 case *TimeoutOccurred:return sourceTimeoutReadable(x)
 case *AbortedExceptionally:return sourceAbortedReadable(x)
 case *ParseError,*ParseWarning,*TypecheckerError,*TypecheckerWarning:return sourceDiagnosticReportReadable(e)
 }
 return "",false
}
