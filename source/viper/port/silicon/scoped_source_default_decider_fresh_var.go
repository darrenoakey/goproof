// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Decider.scala514–524,558–586 actual selected Var fresh.
// Actual ClassTag/class authority remains mandatory, no native guesses.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")

type sourceDeciderFreshVarWitness struct{
 self *sourceDeciderFreshVarWitness
 decider *DefaultDeciderT
 factories *sourceSelectedFactoryWitness
 vars *sourceVarModuleWitness
 classTag func()(any,bool)
 runtimeClass func(any)(any,bool)
 funClass func(*Fun)(any,bool)
 varClass func()(any,bool)
 classSame func(any,any)(bool,bool)
}
func(w *sourceDeciderFreshVarWitness)known(x *DefaultDeciderT)bool{
 return w!=nil&&w.self==w&&w.decider==x&&sourceDefaultDeciderKnown(x)&&x.sourceDecider.start!=nil&&x.sourceDecider.start.started&&w.factories.known()&&x.sourceDecider.witness.terms.terms.factories==w.factories&&w.vars.known()&&w.classTag!=nil&&w.runtimeClass!=nil&&w.funClass!=nil&&w.varClass!=nil&&w.classSame!=nil
}
func sourceDefaultDeciderFreshVar(x *DefaultDeciderT,name string,sort Sort,pType sourceoption.Option[silver.PType],w *sourceDeciderFreshVarWitness)(*Var,bool){
 if !w.known(x)||!sourceSortKnown(sort)||!pType.Known(){return nil,false}
 // Original explicit (id, Nil, sort, false), then implicit ClassTag[Var].
 args:=sourcewriterlist.Nil[Sort]()
 tag,k:=w.classTag();if !k||tag==nil{return nil,false}
 // Original prover_fresh body: actual independent prover getter and
 // actual ProverStdIO.fresh Function (already emitted its declaration).
 prover,k:=x.Prover().(*Z3ProverStdIOImpl);if !k||prover!=x.sourceDecider.prover{return nil,false}
 ops,k:=sourceZ3BoundOperations(prover);if !k{return nil,false}
 f,k:=sourceZ3ProverFreshFun(prover,name,args,sort,w.factories,ops);if !k{return nil,false}
 dest,k:=w.runtimeClass(tag);if !k||dest==nil{return nil,false}
 actual,k:=w.funClass(f);if !k||actual==nil{return nil,false}
 same,k:=w.classSame(actual,dest);if !k||same{return nil,false}
 // Actual selected classOf[Var] match; unrelated class path held.
 expected,k:=w.varClass();if !k||expected==nil{return nil,false}
 same,k=w.classSame(dest,expected);if !k||!same{return nil,false}
 fields,k:=sourceFunctionArgumentOwner(f);if !k||!fields.args.Known()||!fields.args.IsEmpty(){return nil,false}
 module,k:=sourceVarModule(w.vars);if !k{return nil,false}
 term,k:=sourceVarFactoryApply(module,f.Id(),f.ResultSort(),false,w.vars);if !k{return nil,false}
 if !sourceSelectedFactoryModule(FunctionDeclObj,w.factories){return nil,false}
 declaration,k:=sourceFunctionDeclApply(FunctionDeclObj,term,w.factories);if !k{return nil,false}
 before:=x.sourceDecider.start.functions
 x.sourceDecider.start.functions,k=before.incl(declaration);if !k{return nil,false}
 // Original debugMode after complete prover_fresh and fresh declaration
 // recording; selected false never demands pType.get.
 if x.sourceDecider.witness.provider.self_.DebugMode(){return nil,false}
 return term,true
}
func sourceDefaultDeciderFreshAnonymous(x *DefaultDeciderT,sort Sort,pType sourceoption.Option[silver.PType],w *sourceDeciderFreshVarWitness)(*Var,bool){return sourceDefaultDeciderFreshVar(x,"$t",sort,pType,w)}
