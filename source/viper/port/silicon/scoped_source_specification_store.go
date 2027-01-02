// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionVerificationUnit.scala checkSpecificationWelldefinedness
// selected argument Store and result binding with debugging false.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
func sourceSpecificationStoreKeys()(*scalachamp.Ops[silver.AbstractLocalVar],bool){
 return scalachamp.NewOps(
  func(a silver.AbstractLocalVar)(uint32,bool){switch x:=a.(type){case *silver.LocalVar:return silver.SourceLocalVarHash(x);case *silver.Result:return silver.ScopedSourceFunctionResultHash(x)};return 0,false},
  func(a,b silver.AbstractLocalVar)(bool,bool){
   switch x:=a.(type){case *silver.LocalVar:
    if !silver.SourceLocalVarAdmitted(x){return false,false}
    switch y:=b.(type){case *silver.LocalVar:if !silver.SourceLocalVarAdmitted(y){return false,false};return silver.SourceLocalVarEqual(x,y);case *silver.Result:return false,silver.ScopedSourceFunctionResultKnown(y)}
   case *silver.Result:
    if !silver.ScopedSourceFunctionResultKnown(x){return false,false}
    switch y:=b.(type){case *silver.Result:return silver.ScopedSourceFunctionResultEqual(x,y);case *silver.LocalVar:return false,silver.SourceLocalVarAdmitted(y)}
   };return false,false
  },
  func(a,b silver.AbstractLocalVar)(bool,bool){
   switch x:=a.(type){case *silver.LocalVar:
    if !silver.SourceLocalVarAdmitted(x){return false,false};switch y:=b.(type){case *silver.LocalVar:if !silver.SourceLocalVarAdmitted(y){return false,false};return silver.SourceLocalVarSame(x,y);case *silver.Result:return false,silver.ScopedSourceFunctionResultKnown(y)}
   case *silver.Result:
    if !silver.ScopedSourceFunctionResultKnown(x){return false,false};switch y:=b.(type){case *silver.Result:return x==y,silver.ScopedSourceFunctionResultKnown(y);case *silver.LocalVar:return false,silver.SourceLocalVarAdmitted(y)}
   };return false,false
  })
}
type sourceSpecificationStoreWitness struct{
 self *sourceSpecificationStoreWitness;owner *sourceStateEmptyOwnersWitness
 debug func()(bool,bool)
 packageModule func()bool
 // Original actual universal Tuple2 value comparison, required only
 // if a duplicate key is encountered by an immutable builder.
 pairEqual func(*sourceStateStorePair,*sourceStateStorePair)(bool,bool)
}
func(w *sourceSpecificationStoreWitness)known()bool{return w!=nil&&w.self==w&&w.owner.known()&&w.debug!=nil&&w.packageModule!=nil&&w.pairEqual!=nil}
func sourceSpecificationStore(data *FunctionData,f *silver.Function,w *sourceSpecificationStoreWitness)(*MapBackedStore,bool){
 if !w.known()||!sourceFunctionDataInitialKnown(data)||data.programFunction!=f{return nil,false}
 keys,k:=sourceSpecificationStoreKeys();if !k{return nil,false}
 formals,k:=sourceFunctionDataInitialFormalMap(data);if !k{return nil,false}
 // Original complete strict argsStore map before any Store receiver.
 args,k:=scala21318treeseqmap.SourceTypedTreeSeqStrictMap(formals,keys,w.pairEqual,func(p *scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*Var])(*scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair],bool){
  if p==nil||!sourceVarKnown(p.Value){return nil,false}
  dbg,k:=w.debug();if !k||dbg{return nil,false}
  binding:=&sourceStateStorePair{term:p.Value,exp:sourceoption.None[silver.Exp]()}
  return &scala21318treeseqmap.SourceTypedTreeSeqPair[silver.AbstractLocalVar,*sourceStateStorePair]{Key:p.Key,Value:binding},true
 });if !k{return nil,false}
 // Original Store module before argsStore + (function.result -> (...)).
 module,k:=sourceStateStoreModule(w.owner);if !k||module!=StoreObj{return nil,false}
 result:=f.Result();if !silver.ScopedSourceFunctionResultKnown(result){return nil,false}
 formal:=data.sourceFunctionPrefix.formalResult;if !sourceVarKnown(formal){return nil,false}
 exp,k:=sourceoption.CovariantView[*silver.LocalVarWithVersion,silver.Exp](data.sourceFunctionPrefix.valFormalResultExp);if !k||!exp.IsEmpty(){return nil,false}
 pair:=&sourceStateStorePair{term:formal,exp:exp}
 args,k=args.Updated(result,pair);if !k{return nil,false}
 // Original Store.apply(bindings) new MapBackedStore(toMap(bindings)).
 if !w.owner.class("MapBackedStore")||!w.packageModule()||!w.owner.mapEmpty(){return nil,false}
 empty,k:=scala21318treeseqmap.NewEmptySourceTypedTreeSeqMap[silver.AbstractLocalVar,*sourceStateStorePair](keys);if !k{return nil,false}
 values,k:=empty.ConcatMap(args,w.pairEqual);if !k{return nil,false}
 x:=&MapBackedStore{};x.sourceStore=&sourceStateStoreOwner{self:x,w:w.owner,values:values}
 return x,sourceStateStoreKnown(x)
}

