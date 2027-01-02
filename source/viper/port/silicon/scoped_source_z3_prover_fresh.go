// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ProverStdIO.scala430–438 fresh function, selected actual
// source List arguments and concrete term renderer/provider.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"

func sourceZ3ProverFreshFun(x *Z3ProverStdIOImpl,name string,args sourcewriterlist.List[Sort],result Sort,factories *sourceSelectedFactoryWitness,w *sourceZ3OperationEffects)(*Fun,bool){
 if _,k:=sourceZ3OperationsInputs(x,w);!k||!args.Known()||!sourcewriterlist.Forall(args,sourceSortKnown)||!sourceSortKnown(result)||!factories.known(){return nil,false}
 // Original retained identifierFactory, actual fresh, then independent
 // Fun and FunctionDecl companion occurrences.
 id,k:=sourceDefaultIdentifierFactoryFresh(x.sourceStdIO.ids,name);if !k{return nil,false}
 if !sourceSelectedFactoryModule(FunObj,factories){return nil,false}
 fun,k:=sourceFunApply(FunObj,id,args,result,factories);if !k{return nil,false}
 if !sourceSelectedFactoryModule(FunctionDeclObj,factories){return nil,false}
 decl,k:=sourceFunctionDeclApply(FunctionDeclObj,fun,factories);if !k{return nil,false}
 // Original emit(termConverter.convert(decl)), not Prover.declare.
 text,k:=sourceSMTConvertDecl(x.sourceStdIO.converter,decl);if !k||!sourceZ3ProverEmit(x,text,w){return nil,false}
 return fun,true
}
