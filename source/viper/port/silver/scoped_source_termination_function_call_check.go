// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FunctionCheck.scala202–285 selected actual FuncApp/FContext.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp")
func sourceFunctionProofBufferAppend(b *sourceResolverBuffer[Stmt],stmts SourceDomainSeq[Stmt])bool{
 // Original ArrayBuffer.appendAll(non-ArrayBuffer) delegates Growable.addAll,
 // complete actual mapped receiver before independent append callback.
 return sourceLibrarySeqForall(stmts,b.addOne)
}
func sourceFunctionOldCondition(t *DecreasesTuple)(sourceoption.Option[Exp],bool){
 no:=sourceoption.None[Exp]()
 fields,k:=sourceDecreasesFields(t);if !k{return no,false}
 if fields.cond.IsEmpty(){return no,true}
 var old Exp=NewOld(fields.cond.Get(),NoPosition,NoInfo,NoTrafos)
 return sourceoption.Some(old),true
}
func sourceFunctionOldTuple(t *DecreasesTuple)(SourceDomainSeq[Exp],bool){
 fields,k:=sourceDecreasesFields(t);if !k{return SourceDomainSeq[Exp]{},false}
 return sourceLibrarySeqMap(fields.tuple,func(e Exp)(Exp,bool){return NewOld(e,NoPosition,NoInfo,NoTrafos),sourcePureFunctionNodeOwned(e)})
}
func sourceFunctionReplacedCondition(t *DecreasesTuple,m scalachamp.Map[*LocalVar,Exp])(sourceoption.Option[Exp],bool){
 no:=sourceoption.None[Exp]();fields,k:=sourceDecreasesFields(t);if !k{return no,false}
 if fields.cond.IsEmpty(){return no,true}
 e,k:=sourceTerminationReplaceArguments(fields.cond.Get(),m);if !k{return no,false};return sourceoption.Some(e),true
}
func sourceFunctionReplacedTuple(t *DecreasesTuple,m scalachamp.Map[*LocalVar,Exp])(SourceDomainSeq[Exp],bool){
 fields,k:=sourceDecreasesFields(t);if !k{return SourceDomainSeq[Exp]{},false}
 return sourceLibrarySeqMap(fields.tuple,func(e Exp)(Exp,bool){return sourceTerminationReplaceArguments(e,m)})
}
func sourceTerminationFunctionCallCheck(b *FunctionCheckBase,call *FuncApp,c *FContext,next sourceTerminationTransformExp)(Stmt,bool){
 if next==nil{return nil,false}
 o,k:=sourceFunctionCheckFields(b);if !k{return nil,false}
 ctx,k:=sourceFunctionContextFields(c);if !k||ctx.outer!=b{return nil,false}
 // Original fresh ArrayBuffer before actual args getter/map.
 stmts:=sourceResolverEmptyBuffer[Stmt]()
 args,k:=sourceProgramFunctionAppArgs(call);if !k{return nil,false}
 argChecks,k:=sourceLibrarySeqMap(args,func(a Exp)(Stmt,bool){return next(a,c,false)});if !k||!sourceFunctionProofBufferAppend(stmts,argChecks){return nil,false}
 caller,k:=sourceFunctionSpecByName(b,c.FunctionName());if !k{return nil,false}
 callerSpec,k:=sourceDecreasesSpecificationFields(caller);if !k{return nil,false}
 if callerSpec.tuple.IsDefined(){
    callerTuple:=callerSpec.tuple.Get()
    p:=o.self.Program();if _,k:=ScopedSourceProgramFieldsOf(p);!k{return nil,false}
    callee:=p.FindFunction(call.Funcname());if !sourceFunctionGraphKeyKnown(callee){return nil,false}
    calleeArgs,k:=sourceProgramFunctionAppArgs(call);if !k{return nil,false}
    formalMap,k:=sourceFunctionArgumentsMap(callee,calleeArgs);if !k{return nil,false}
    calleeDec,k:=sourceFunctionSpecByName(b,callee.Name());if !k{return nil,false}
    recursive,k:=ctx.recursive.Contains(callee);if !k{return nil,false}
    if recursive{
       errT,k:=sourceFunctionTerminationErrTrafo(call);if !k{return nil,false}
       factory,k:=sourceNewReasonTrafoFactory(callerTuple);if !k{return nil,false}
       oldCond,k:=sourceFunctionOldCondition(callerTuple);if !k{return nil,false}
       oldTuple,k:=sourceFunctionOldTuple(callerTuple);if !k{return nil,false}
       calleeSpec,k:=sourceDecreasesSpecificationFields(calleeDec);if !k{return nil,false}
       var checks sourcewriterlist.List[Stmt]
       if calleeSpec.tuple.IsDefined(){
          t:=calleeSpec.tuple.Get()
          reason,k:=sourceReasonFactoryGenerate(factory,t,2);if !k{return nil,false}
          cond,k:=sourceFunctionReplacedCondition(t,formalMap);if !k{return nil,false}
          assertion,k:=sourceTerminationCreateConditionCheck(oldCond,cond,errT,reason,sourceTerminationWithReasonMeta);if !k{return nil,false}
          tuple,k:=sourceFunctionReplacedTuple(t,formalMap);if !k{return nil,false}
          tr,cast:=o.self.(*Trafo);if !cast{return nil,false}
          tupleAssertion,k:=sourceTerminationCreateTupleCheck(&tr.DecreasesCheckBase,oldCond,oldTuple,tuple,errT,factory);if !k{return nil,false}
          checks=sourcewriterlist.Literal[Stmt](assertion,tupleAssertion)
       }else{
          reason,k:=sourceReasonFactoryGenerate(factory,callee,2);if !k{return nil,false}
          var lit Exp=NewFalseLit(NoPosition,NoInfo,NoTrafos)
          assertion,k:=sourceTerminationCreateConditionCheck(oldCond,sourceoption.Some(lit),errT,reason,sourceTerminationWithReasonMeta);if !k{return nil,false}
          checks=sourcewriterlist.Literal[Stmt](assertion)
       }
       if !sourceFunctionProofBufferAppend(stmts,SourceDomainSeqList(checks)){return nil,false}
    }else{
       errT,k:=sourceFunctionTerminationErrTrafo(call);if !k{return nil,false}
       factory,k:=sourceNewReasonTrafoFactory(callerTuple);if !k{return nil,false}
       reason,k:=sourceReasonFactoryGenerate(factory,callee,1);if !k{return nil,false}
       oldCond,k:=sourceFunctionOldCondition(callerTuple);if !k{return nil,false}
       cond,k:=sourceDecreasesTerminationCondition(calleeDec);if !k{return nil,false}
       replaced,k:=sourceTerminationReplaceArguments(cond,formalMap);if !k{return nil,false}
       assertion,k:=sourceTerminationCreateConditionCheck(oldCond,sourceoption.Some(replaced),errT,reason,sourceTerminationWithReasonMeta);if !k||!stmts.addOne(assertion){return nil,false}
    }
 }
 // No caller tuple still preserves mapped argument checks.
 statements,k:=stmts.toSeq();if !k{return nil,false}
 return sourceTerminationProofSeqn(statements,sourcewriterlist.Nil[Declaration](),NoPosition,NoInfo,NoTrafos)
}
