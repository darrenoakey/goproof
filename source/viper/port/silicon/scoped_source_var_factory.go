// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala Var companion/GeneralCondFlyweightFactory selected
// actualCreate path when current config.useFlyweight is false.
package silicon
import "gobra-direct/viper/silver"
type sourceVarModuleWitness struct{
 self *sourceVarModuleWitness
 modules *sourceAtomicSortModuleWitness
 poolEffects *sourceTrieCtorEffects
 access func(*VarObjT)(firstInitialization,known bool)
 useFlyweight func()(bool,bool) // actual current Verifier.config then its original Lazy
}
type sourceVarFactoryOwner struct{self *VarObjT;witness *sourceVarModuleWitness;pool *sourceVarTrieMap}
func(w *sourceVarModuleWitness)known()bool{return w!=nil&&w.self==w&&w.modules!=nil&&w.modules.self==w.modules&&w.modules.access!=nil&&w.poolEffects.known()&&w.access!=nil&&w.useFlyweight!=nil}
func sourceVarFactoryKnown(x *VarObjT,w *sourceVarModuleWitness)bool{
 if x==nil||x!=VarObj||!w.known()||x.sourceVarFactory==nil{return false};o:=x.sourceVarFactory
 return o.self==x&&o.witness==w&&o.pool!=nil&&o.pool.effects==w.poolEffects&&sourceVarTrieMapInitiallyKnown(o.pool)
}
func sourceVarModule(w *sourceVarModuleWitness)(*VarObjT,bool){
 if !w.known(){return nil,false}
 x:=VarObj;first,k:=w.access(x);if !k{return nil,false}
 if first{
  if x.sourceVarFactory!=nil{return nil,false}
  // Original GeneralCondFlyweightFactory eager pool before object
  // publication. No ordinary Go pool is used as evidence or fallback.
  pool,k:=sourceNewVarTrieMap(w.poolEffects);if !k{return nil,false}
  x.sourceVarFactory=&sourceVarFactoryOwner{x,w,pool}
 }
 return x,sourceVarFactoryKnown(x,w)
}
func sourceVarFactoryApply(x *VarObjT,id Identifier,sort Sort,wildcard bool,w *sourceVarModuleWitness)(*Var,bool){
 if !sourceVarFactoryKnown(x,w){return nil,false}
 // Original apply tuple then createIfNonExistent config demand.
 tuple:=&sourceVarArguments{id,sort,wildcard}
 fly,k:=w.useFlyweight();if !k||fly{return nil,false} // concurrent getOrElseUpdate held
 return sourceActualCreateVar(tuple,w.modules)
}
func(x *VarObjT)requireOrdinaryVarFactory(){if x.sourceVarFactory!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Var module native pool held"})}}
