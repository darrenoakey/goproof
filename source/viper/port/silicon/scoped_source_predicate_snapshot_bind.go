// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original PredicateSnapGenerator actual concrete selected dependencies.
package silicon
import("gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/silver")
type sourcePredicateSnapKeys struct{
 self *sourcePredicateSnapKeys;generator *PredicateSnapGenerator
 access func(*silver.PredicateAccess,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
 predicate func(*silver.Predicate,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
}
func sourceBindPredicateSnapEffects(x *PredicateSnapGenerator,keys *sourcePredicateSnapKeys,ids *sourceIdentifierModuleWitness,vars *sourceVarModuleWitness)(*sourcePredicateSnapEffects,bool){
 owner,k:=sourcePredicateSnapFields(x);if !k||keys==nil||keys.self!=keys||keys.generator!=x||keys.access==nil||keys.predicate==nil||!ids.known()||!vars.known(){return nil,false}
 c,k:=owner.converter.(*DefaultSymbolConverterImpl);if !k{return nil,false}
 s,k:=owner.supporter.(*DefaultSnapshotSupporter);if !k||s==nil{return nil,false}
 sw:=s.sourceSnapshot;if !sw.known(s)||sw.converter!=c||sw.factory.modules!=vars.modules{return nil,false}
 w:=&sourcePredicateSnapEffects{generator:x,keyForAccess:keys.access,keyForPredicate:keys.predicate,
  optimalSnapshotSort:func(actual SnapshotSupporter,e silver.Exp,p *silver.Program)(*sourcePredicateSnapSortPair,bool){if actual!=s{return nil,false};return sourceOptimalSnapshotSort(s,e,p,sw)},
  snapSort:sw.snapSort,
  identifierModule:func()(*IdentifierObjT,bool){return sourceIdentifierModule(ids)},
  identifier:func(module *IdentifierObjT,name string)(Identifier,bool){return sourceIdentifierApply(module,name,ids)},
  toSort:func(actual SymbolConverter,t silver.Type)(Sort,bool){if actual!=c{return nil,false};return sourceSymbolConverterToSort(c,t,sw.factory)},
  variableModule:func()(*VarObjT,bool){return sourceVarModule(vars)},
  variable:func(module *VarObjT,id Identifier,sort Sort,wildcard bool)(*Var,bool){return sourceVarFactoryApply(module,id,sort,wildcard,vars)},
 };w.self=w;return w,w.known(x)
}
