// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionDataLocalPair struct{arg *silver.LocalVarDecl;local *silver.LocalVar}
type sourceFunctionDataFormalEffects struct{
 self *sourceFunctionDataFormalEffects
 packageModule,mapModule func()bool
 symbolConverter *DefaultSymbolConverterImpl;sorts *sourceSymbolSortFactory
 identifierFactory *DefaultIdentifierFactory
 vars *sourceVarModuleWitness
 varEqual func(*Var,*Var)(bool,bool)
}
func(w *sourceFunctionDataFormalEffects)known()bool{return w!=nil&&w.self==w&&w.packageModule!=nil&&w.mapModule!=nil&&w.sorts.known(w.symbolConverter)&&sourceDefaultIdentifierFactoryKnown(w.identifierFactory)&&w.vars.known()&&w.varEqual!=nil}
func sourceFunctionDataFormalArgs(function *silver.Function,w *sourceFunctionDataFormalEffects)(scala21318treeseqmap.SourceTypedTreeSeqMap[silver.AbstractLocalVar,*Var],bool){
 var no scala21318treeseqmap.SourceTypedTreeSeqMap[silver.AbstractLocalVar,*Var]
 // Original toMap receiver before actual for-comprehension argument.
 if !w.known()||!w.packageModule(){return no,false}
 formals,k:=silver.ScopedSourceSiliconFunctionFormals(function);if !k{return no,false}
 // Original compiler value definition enumerator translates to a complete
 // strict map producing (arg,x), then independent strict yield map.
 locals,k:=silver.ScopedSourceSiliconMapSeq(formals,func(arg *silver.LocalVarDecl)(*sourceFunctionDataLocalPair,bool){
  if arg==nil||arg.Self()!=arg{return nil,false};local:=arg.LocalVar();if !silver.SourceLocalVarAdmitted(local){return nil,false};return &sourceFunctionDataLocalPair{arg,local},true
 });if !k{return no,false}
 pairs,k:=silver.ScopedSourceSiliconMapSeq(locals,func(pair *sourceFunctionDataLocalPair)(*scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*Var],bool){
  if pair==nil||!silver.SourceLocalVarAdmitted(pair.local){return nil,false};x:=pair.local
  // Original Var module before actual identifierFactory.fresh(x.name),
  // then independent converter.toSort(x.typ), then false.
  module,k:=sourceVarModule(w.vars);if !k{return nil,false}
  id,k:=sourceDefaultIdentifierFactoryFresh(w.identifierFactory,x.Name());if !k{return nil,false}
  sort,k:=sourceSymbolConverterToSort(w.symbolConverter,x.Typ(),w.sorts);if !k{return nil,false}
  v,k:=sourceVarFactoryApply(module,id,sort,false,w.vars);if !k{return nil,false}
  return &scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*Var]{Key:x,Value:v},true
 });if !k||!w.mapModule(){return no,false}
 // Original Map.empty ++ complete retained source family; selected actual
 // LocalVar key hashes/equality/identity and value comparison witness.
 keys,k:=scalachamp.NewOps(func(a silver.AbstractLocalVar)(uint32,bool){v,k:=a.(*silver.LocalVar);if !k||!silver.SourceLocalVarAdmitted(v){return 0,false};return silver.SourceLocalVarHash(v)},func(a,b silver.AbstractLocalVar)(bool,bool){x,k1:=a.(*silver.LocalVar);y,k2:=b.(*silver.LocalVar);if !k1||!k2||!silver.SourceLocalVarAdmitted(x)||!silver.SourceLocalVarAdmitted(y){return false,false};return silver.SourceLocalVarEqual(x,y)},func(a,b silver.AbstractLocalVar)(bool,bool){x,k1:=a.(*silver.LocalVar);y,k2:=b.(*silver.LocalVar);if !k1||!k2||!silver.SourceLocalVarAdmitted(x)||!silver.SourceLocalVarAdmitted(y){return false,false};return silver.SourceLocalVarSame(x,y)});if !k{return no,false}
 empty,k:=scala21318treeseqmap.NewEmptySourceTypedTreeSeqMap[silver.AbstractLocalVar,*Var](keys);if !k{return no,false}
 if list,k:=silver.ScopedSourceSiliconDomainSeqList(pairs);k{return empty.ConcatPairs(list,w.varEqual)}
 vector,k:=silver.ScopedSourceSiliconDomainSeqVector(pairs);if !k{return no,false};return empty.ConcatVectorPairs(vector,w.varEqual)
}
func sourceFunctionDataFormalResult(function *silver.Function,w *sourceFunctionDataFormalEffects)(*Var,bool){
 if !w.known(){return nil,false};if _,k:=silver.ScopedSourceSiliconFunctionFormals(function);!k{return nil,false}
 // Original Var receiver, independent function.result.name and result.typ
 // (def result constructs a fresh Result each time).
 module,k:=sourceVarModule(w.vars);if !k{return nil,false}
 id,k:=sourceDefaultIdentifierFactoryFresh(w.identifierFactory,function.Result().Name());if !k{return nil,false}
 sort,k:=sourceSymbolConverterToSort(w.symbolConverter,function.Result().Typ(),w.sorts);if !k{return nil,false}
 return sourceVarFactoryApply(module,id,sort,false,w.vars)
}
