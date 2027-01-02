// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala69–148, selected two MethodCall rule bodies.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceMethodCallCallee(b *MethodCheckBase,call *MethodCall)(*Method,bool){
 o,k:=sourceMethodCheckFields(b);if !k{return nil,false}
 program:=o.self.Program()
 name:=call.MethodName()
 if _,k:=ScopedSourceProgramFieldsOf(program);!k{return nil,false}
 program.MethodsByName()
 found:=sourceProgramNameGet(&program.sourceProgram.methodsNames,name);if found.IsEmpty(){return nil,false}
 f:=found.Get();_,k=sourceProgramMethodCallFields(f);return f,k
}
func sourceMethodCallCheck(b *MethodCheckBase,call *MethodCall,methodName string,recursive bool)(Stmt,bool){
 o,k:=sourceMethodCheckFields(b);if !k{return nil,false}
 if _,_,k:=sourceProgramMethodActualFields(call);!k{return nil,false}
 // Actual rule body after the separate original recursive-case guard.
 caller,k:=sourceMethodSpecByName(b,methodName);if !k{return nil,false}
 callerSpec,k:=sourceDecreasesSpecificationFields(caller);if !k{return nil,false}
 if callerSpec.tuple.IsEmpty(){return call,true}
 callerTuple:=callerSpec.tuple.Get()
 called,k:=sourceMethodCallCallee(b,call);if !k{return nil,false}
 formal,k:=sourceMethodArgumentsMap(called,call);if !k{return nil,false}
 dest,k:=sourceMethodSpecByName(b,call.MethodName());if !k{return nil,false}
 errT,k:=sourceMethodTerminationErrTrafo(call,2);if !k{return nil,false}
 factory,k:=sourceNewReasonTrafoFactory(callerTuple);if !k{return nil,false}
 var checks sourcewriterlist.List[Stmt]
 if recursive{
    oldCond,k:=sourceFunctionOldCondition(callerTuple);if !k{return nil,false}
    oldTuple,k:=sourceFunctionOldTuple(callerTuple);if !k{return nil,false}
    spec,k:=sourceDecreasesSpecificationFields(dest);if !k{return nil,false}
    if spec.tuple.IsDefined(){
       t:=spec.tuple.Get()
       reason,k:=sourceReasonFactoryGenerate(factory,t,2);if !k{return nil,false}
       cond,k:=sourceFunctionReplacedCondition(t,formal);if !k{return nil,false}
       conditionAssertion,k:=sourceTerminationCreateConditionCheck(oldCond,cond,errT,reason,sourceTerminationWithReasonMeta);if !k{return nil,false}
       tuple,k:=sourceFunctionReplacedTuple(t,formal);if !k{return nil,false}
       tr,k:=o.self.(*Trafo);if !k{return nil,false}
       tupleAssertion,k:=sourceTerminationCreateTupleCheck(&tr.DecreasesCheckBase,oldCond,oldTuple,tuple,errT,factory);if !k{return nil,false}
       checks=sourcewriterlist.Literal[Stmt](conditionAssertion,tupleAssertion)
    }else{
       reason,k:=sourceReasonFactoryGenerate(factory,called,2);if !k{return nil,false}
       var lit Exp=NewFalseLit(NoPosition,NoInfo,NoTrafos)
       assertion,k:=sourceTerminationCreateConditionCheck(oldCond,sourceoption.Some(lit),errT,reason,sourceTerminationWithReasonMeta);if !k{return nil,false}
       checks=sourcewriterlist.Literal[Stmt](assertion)
    }
    // Original checks :+ mc after actual checks List constructed.
    checks=sourcewriterlist.AppendOne(checks,Stmt(call))
 }else{
    reason,k:=sourceReasonFactoryGenerate(factory,called,1);if !k{return nil,false}
    oldCond,k:=sourceFunctionOldCondition(callerTuple);if !k{return nil,false}
    condition,k:=sourceDecreasesTerminationCondition(dest);if !k{return nil,false}
    replaced,k:=sourceTerminationReplaceArguments(condition,formal);if !k{return nil,false}
    assertion,k:=sourceTerminationCreateConditionCheck(oldCond,sourceoption.Some(replaced),errT,reason,sourceTerminationWithReasonMeta);if !k{return nil,false}
    checks=sourcewriterlist.Literal[Stmt](assertion,call)
 }
 // Original first-list checks and Nil then position, NoInfo and
 // independent actual NodeTrafo(mc) in second list.
 decls:=sourcewriterlist.Nil[Declaration]()
 pos:=call.Pos()
 trafo,k:=newSourceNodeTrafo(call);if !k{return nil,false}
 return sourceTerminationProofSeqn(checks,decls,pos,NoInfo,trafo)
}
