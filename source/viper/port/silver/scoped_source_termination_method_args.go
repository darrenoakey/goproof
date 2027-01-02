// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala73–74,122–123.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceMethodArgumentsMap(callee *Method,call *MethodCall)(scalachamp.Map[*LocalVar,Exp],bool){
 var no scalachamp.Map[*LocalVar,Exp]
 f,k:=sourceProgramMethodCallFields(callee);if !k{return no,false}
 // Actual complete formalArgs.map before independent mc.args.
 keys,k:=sourceLibrarySeqMap(f.args,func(d *LocalVarDecl)(*LocalVar,bool){
   if !sourcePureFunctionNodeOwned(d){return nil,false}
   v:=d.LocalVar();return v,sourcePureFunctionNodeOwned(v)&&SourceLocalVarAdmitted(v)
 });if !k{return no,false}
 args,_,k:=sourceProgramMethodActualFields(call);if !k{return no,false}
 pairs,k:=sourceFunctionArgumentPairs(keys,args);if !k{return no,false}
 return sourceTerminationArgumentMapFromPairs(pairs)
}
func sourceMethodTerminationErrTrafo(n ErrorNode,kind uint8)(*ErrTrafo,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 switch kind{
 case 2:
   switch x:=n.(type){
   case *MethodCall:if _,_,k:=sourceProgramMethodActualFields(x);!k{return nil,false}
   case *While:if !sourceTerminationProductKnown(x){return nil,false}
   default:return nil,false
   }
 case 3:if x,k:=n.(*DecreasesTuple);!k{return nil,false}else if _,k:=sourceDecreasesFields(x);!k{return nil,false}
 default:return nil,false
 }
 // Original total PF: fresh selected error for AssertFailed, identity
 // fallback for other qualified concrete Termination errors.
 known:=func(e AbstractVerificationError)bool{
   if a,k:=e.(*AssertFailed);k{return sourceAssertFailedKnown(a)}
   if x,k:=e.(AbstractTerminationError);k{_,known:=sourceTerminationVerificationErrorFields(x);return known}
   return false
 }
 pf,k:=newSourceErrorPF(func(e AbstractVerificationError)(bool,bool){return true,known(e)},func(e AbstractVerificationError)(AbstractVerificationError,bool){
   if !known(e){return nil,false}
   if a,k:=e.(*AssertFailed);k{o:=a.sourceAssertFailed;return sourceNewTerminationVerificationError(kind,n,o.reason,o.cached)}
   return e,true
 });if !k{return nil,false}
 return sourceNewErrTrafo(pf)
}
