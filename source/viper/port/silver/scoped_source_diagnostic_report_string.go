// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original AbstractError.toString.
package silver
import "strings"
func sourceDiagnosticErrorMarked(e AbstractError)bool{
 switch x:=e.(type){
 case *ParseError:return x!=nil&&x.sourceReport!=nil
 case *ParseWarning:return x!=nil&&x.sourceReport!=nil
 case *TypecheckerError:return x!=nil&&x.sourceReport!=nil
 case *TypecheckerWarning:return x!=nil&&x.sourceReport!=nil
 case *ConsistencyError:return x!=nil&&x.sourceConsistency!=nil
 case *TimeoutOccurred:return x!=nil&&x.sourceTimeout!=nil
 case *AbortedExceptionally:return x!=nil&&x.sourceAborted!=nil
 }
 return false
}
func sourceDiagnosticErrorString(e AbstractError)(string,bool){
 // Original readableMessage first, then independent pos.toString.
 msg,k:=sourceActualErrorReadable(e);if !k{return "",false}
 pos,k:=sourceDiagnosticPositionString(e.Pos());if !k{return "",false}
 value:=msg
 if !strings.Contains(msg,pos){value=msg+" ("+pos+")"}
 if e.Cached(){value+=" - cached"}
 return value,true
}
