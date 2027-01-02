// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original NestedPredicates.scala42–70,171–173.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceNestedGenerateUnfold(b *NestedPredicatesBase,pap *PredicateAccessPredicate)(Stmt,bool){
 o,k:=sourceNestedPredicatesFields(b);if !k||!sourcePureFunctionNodeOwned(pap){return nil,false}
 if _,k:=ScopedSourceAccessPermissionOption(pap);!k{return nil,false}
 nested,k:=sourceNestedPredicateFunction(b);if !k{return nil,false}
 if nested.IsEmpty(){
   pos:=pap.Pos()
   err,k:=sourceNewConsistencyError("nestedPredicates function is needed but not declared.",pos);if !k{return nil,false}
   t,k:=o.self.(*Trafo);if !k{return nil,false}
   owner,k:=sourceTrafoFields(t);if !k||!owner.report(err){return nil,false}
   return actualSourceParsedEmptyStmt(),true
 }
 loc,k:=sourceNestedPredicateLocation(pap);if !k{return nil,false}
 varP,k:=sourceNestedUniquePredicateInstanceVar(b,loc);if !k{return nil,false}
 assLocation:=varP.LocalVar()
 loc,k=sourceNestedPredicateLocation(pap);if !k{return nil,false}
 assign,k:=sourceNestedGeneratePredicateAssign(assLocation,loc);if !k{return nil,false}
 unfold:=NewUnfold(pap,NoPosition,NoInfo,NoTrafos)
 program:=o.self.Program()
 loc,k=sourceNestedPredicateLocation(pap);if !k{return nil,false}
 name:=loc.PredicateName()
 if _,k:=ScopedSourceProgramFieldsOf(program);!k{return nil,false}
 program.PredicatesByName()
 found:=sourceProgramNameGet(&program.sourceProgram.predicatesNames,name);if found.IsEmpty(){return nil,false}
 pred:=found.Get()
 // Original pred.body match. The owner qualification reads both
 // retained fields but defers the actual formal map to Some.
 formals,body,k:=sourceProgramPredicateCallFields(pred);if !k{return nil,false}
 var nestedStmt Stmt
 if body.IsDefined(){
   value:=body.Get()
   formalArgs,k:=sourceNestedFormalMap(formals,func()(SourceDomainSeq[Exp],bool){
     loc,k:=sourceNestedPredicateLocation(pap);if !k{return SourceDomainSeq[Exp]{},false}
     return sourceProgramPredicateAppArgs(loc)
   });if !k{return nil,false}
   replaced,k:=sourceNestedReplaceFormalArguments(value,formalArgs);if !k{return nil,false}
   perm:=pap.Perm()
   nestedStmt,k=sourceNestedTransformPredicateBody(b,replaced,varP,perm);if !k{return nil,false}
 }else{nestedStmt=actualSourceParsedEmptyStmt()}
 return sourceTerminationProofSeqn(sourcewriterlist.Literal[Stmt](assign,unfold,nestedStmt),sourcewriterlist.Literal[Declaration](varP),NoPosition,NoInfo,NoTrafos)
}
