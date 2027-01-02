// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionVerificationUnit.scala167–187 selected normal source
// wrapper, absent proverConfigArgs. Actual handleFunction/State.copy
// and symbolic logger providers remain mandatory.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionVerifyWitness struct{
 self *sourceFunctionVerifyWitness
 supporter *DefaultFunctionsSupporterT
 logger func(*DefaultFunctionsSupporterT)(*logging.Logger,bool)
 debug func(*logging.Logger,func()(string,bool))bool
 annotations *sourceInitialAnnotationModesWitness
 mapModule func()bool
 key func(*silver.Function,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
 constModule func()bool
 factories *sourceSelectedFactoryWitness
 openLog func(*DefaultFunctionsSupporterT,*silver.Function)bool
 closeLog func(*DefaultFunctionsSupporterT)bool
 handle func(*DefaultFunctionsSupporterT,*State,*silver.Function)(VerificationResult,bool)
 selected *sourceFunctionHandleAbstractWitness
}
func(w *sourceFunctionVerifyWitness)known(x *DefaultFunctionsSupporterT)bool{
 return w!=nil&&w.self==w&&w.supporter==x&&sourceFunctionsSupporterKnown(x)&&w.logger!=nil&&w.debug!=nil&&w.annotations.known()&&w.mapModule!=nil&&w.key!=nil&&w.constModule!=nil&&w.factories.known()&&w.openLog!=nil&&w.closeLog!=nil&&((w.handle!=nil&&w.selected==nil)||(w.handle==nil&&w.selected!=nil&&w.selected.self==w.selected&&w.selected.wrapper==w))
}
func sourceFunctionVerifyDecider(x *DefaultFunctionsSupporterT)(*DefaultDeciderT,bool){
 d,k:=x.sourceFunctionsSupporter.witness.decider(x.verifier);if !k{return nil,false};actual,k:=d.(*DefaultDeciderT);return actual,k&&sourceDefaultDeciderKnown(actual)
}
func sourceFunctionVerifyProver(x *DefaultFunctionsSupporterT)(*Z3ProverStdIOImpl,*sourceZ3OperationEffects,bool){
 d,k:=sourceFunctionVerifyDecider(x);if !k{return nil,nil,false}
 p,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||p!=d.sourceDecider.prover{return nil,nil,false}
 ops,k:=sourceZ3BoundOperations(p);return p,ops,k
}
func sourceFunctionVerifyData(x *DefaultFunctionsSupporterT,f *silver.Function,w *sourceFunctionVerifyWitness)(*FunctionData,bool){
 if !w.known(x){return nil,false}
 // Original functionData receiver before independently demanded name.
 mapping:=x.sourceFunctionsSupporter.functionData;name:=f.Name()
 key,k:=w.key(f,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
 raw,k:=mapping.Apply(key);if !k{return nil,false}
 d,k:=raw.(*FunctionData);return d,k&&sourceFunctionDataInitialKnown(d)&&d.programFunction==f
}
func sourceFunctionVerifyConst(x *DefaultFunctionsSupporterT,arg func()(*Var,bool),w *sourceFunctionVerifyWitness)bool{
 // Original decider.prover receiver before ConstDecl companion and
 // argument. Then ConstDecl.apply internally calls FunctionDecl.
 p,ops,k:=sourceFunctionVerifyProver(x);if !k||!w.constModule(){return false}
 v,k:=arg();if !k||!sourceVarKnown(v)||!sourceSelectedFactoryModule(FunctionDeclObj,w.factories){return false}
 decl,k:=sourceFunctionDeclApply(FunctionDeclObj,v,w.factories);return k&&sourceZ3ProverDeclare(p,decl,ops)
}
func sourceFunctionVerifySelected(x *DefaultFunctionsSupporterT,s *State,f *silver.Function,w *sourceFunctionVerifyWitness)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if !w.known(x)||!sourceInitialStateKnown(s)||!silver.ScopedSourceSiliconInitialStateMemberKnown(f){return no,false}
 comment:="---------- FUNCTION "+f.Name()+"----------"
 logger,k:=w.logger(x);if !k||logger==nil||!w.debug(logger,func()(string,bool){return "\n\n"+comment+"\n",true}){return no,false}
 p,_,k:=sourceFunctionVerifyProver(x);if !k{return no,false}
 // Already-qualified actual no-log Z3 Comment is by-name, unforced.
 p.Comment(func()string{return comment})
 annotation,k:=w.annotations.module();if !k||annotation!=AnnotationSupporter{return no,false}
 reporter,k:=x.sourceFunctionsSupporter.witness.reporter(x.verifier);if !k||reporter==nil{return no,false}
 _,found,k:=sourceInitialAnnotationValues(f,annotation.ProverConfigAnnotation,w.annotations);if !k||found{return no,false}
 if !w.mapModule(){return no,false};options:=scala21318treeseqmap.EmptyConfigMap()
 d,k:=sourceFunctionVerifyDecider(x);if !k||!sourceDefaultDeciderSetProverOptions(d,options){return no,false}
 if !w.openLog(x,f){return no,false}
 data,k:=sourceFunctionVerifyData(x,f,w);if !k{return no,false}
 formals,k:=sourceFunctionDataInitialFormalMap(data);if !k{return no,false}
 view,k:=formals.ValuesView();if !k{return no,false};it,k:=view.Iterator();if !k{return no,false}
 for{more,k:=it.HasNext();if !k{return no,false};if !more{break};v,k:=it.Next();if !k||!sourceFunctionVerifyConst(x,func()(*Var,bool){return v,true},w){return no,false}}
 if !sourceFunctionVerifyConst(x,func()(*Var,bool){if !sourceFunctionDataInitialKnown(data){return nil,false};return data.sourceFunctionPrefix.formalResult,true},w){return no,false}
 // Seq factory receiver before actual handleFunction argument.
 if !x.sourceFunctionsSupporter.witness.seqModule(){return no,false};var r VerificationResult;if w.selected!=nil{r,k=sourceFunctionHandleAbstract(x,s,f,w.selected)}else{r,k=w.handle(x,s,f)};if !k{return no,false};if _,k:=sourceSiliconResultFields(r);!k{return no,false}
 results:=sourcewriterlist.Literal(r)
 d,k=sourceFunctionVerifyDecider(x);if !k||!sourceDefaultDeciderResetProverOptions(d)||!w.closeLog(x){return no,false}
 return results,true
}
