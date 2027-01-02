// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original PredicateSnapGenerator.scala constructor/setup/getSnap/reset.
package silicon
import("gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver")
type sourcePredicateSnapOwner struct{
 self *PredicateSnapGenerator
 converter SymbolConverter;supporter SnapshotSupporter
 snapMap,formalVarMap scala21318treeseqmap.SourceValueTreeSeqMap
 maps *sourcePredicateSnapMapWitness
}
func(x *PredicateSnapGenerator)requireOrdinarySnapOwner(){if x.sourceSnap!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source PredicateSnapGenerator ordinary map/lifecycle entry held"})}}
type sourcePredicateSnapMapWitness struct{
 self *sourcePredicateSnapMapWitness
 module,emptyVarargs,canonicalEmpty func()bool
 emptyIterator func()(bool,bool)
}
func(w *sourcePredicateSnapMapWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.emptyVarargs!=nil&&w.canonicalEmpty!=nil&&w.emptyIterator!=nil}
func sourceNewPredicateSnapGenerator(converter SymbolConverter,supporter SnapshotSupporter,w *sourcePredicateSnapMapWitness)(*PredicateSnapGenerator,bool){
 if converter==nil||supporter==nil||!w.known(){return nil,false}
 x:=&PredicateSnapGenerator{symbolConverter:converter,snapshotSupporter:supporter};x.InitSelf(x)
 // Original independent eager Map() factory demands in field order.
 snap,k:=scala21318treeseqmap.NewSourceValueTreeSeqEmptyLiteral(w.module,w.emptyVarargs,w.emptyIterator);if !k{return nil,false}
 formals,k:=scala21318treeseqmap.NewSourceValueTreeSeqEmptyLiteral(w.module,w.emptyVarargs,w.emptyIterator);if !k{return nil,false}
 x.sourceSnap=&sourcePredicateSnapOwner{x,converter,supporter,snap,formals,w};return x,true
}
func sourcePredicateSnapFields(x *PredicateSnapGenerator)(*sourcePredicateSnapOwner,bool){
 if x==nil||x.Self()!=x||x.sourceSnap==nil{return nil,false};o:=x.sourceSnap
 return o,o.self==x&&o.converter==x.symbolConverter&&o.supporter==x.snapshotSupporter&&o.snapMap.Known()&&o.formalVarMap.Known()&&o.maps.known()
}
type sourcePredicateSnapSortPair struct{sort Sort;pure bool}
type sourcePredicateSnapEffects struct{
 self *sourcePredicateSnapEffects;generator *PredicateSnapGenerator
 keyForAccess func(*silver.PredicateAccess,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
 keyForPredicate func(*silver.Predicate,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
 optimalSnapshotSort func(SnapshotSupporter,silver.Exp,*silver.Program)(*sourcePredicateSnapSortPair,bool)
 snapSort func()(Sort,bool)
 identifierModule func()(*IdentifierObjT,bool)
 identifier func(*IdentifierObjT,string)(Identifier,bool)
 toSort func(SymbolConverter,silver.Type)(Sort,bool)
 variableModule func()(*VarObjT,bool)
 variable func(*VarObjT,Identifier,Sort,bool)(*Var,bool)
}
func(w *sourcePredicateSnapEffects)known(x *PredicateSnapGenerator)bool{return w!=nil&&w.self==w&&w.generator==x&&w.keyForAccess!=nil&&w.keyForPredicate!=nil&&w.optimalSnapshotSort!=nil&&w.snapSort!=nil&&w.identifierModule!=nil&&w.identifier!=nil&&w.toSort!=nil&&w.variableModule!=nil&&w.variable!=nil}
type sourcePredicateSnapMapPair struct{key scala21318treeseqmap.SourceTreeSeqKey;value any}
func sourcePredicateSnapSetup(x *PredicateSnapGenerator,program *silver.Program,w *sourcePredicateSnapEffects)bool{
 owner,k:=sourcePredicateSnapFields(x);if !k||!w.known(x){return false}
 return silver.ScopedSourceSiliconPredicateSnapVisit(program,func(access *silver.PredicateAccess,predname string,pred *silver.Predicate)bool{
  key,k:=w.keyForAccess(access,predname);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,predname){return false}
  body,k:=silver.ScopedSourceSiliconPredicateSnapBody(pred);if !k||!body.Known(){return false}
  // Original body.map(actual tuple._1) then by-name getOrElse Snap.
  var selected sourceoption.Option[Sort]
  if body.IsDefined(){
   tuple,k:=w.optimalSnapshotSort(owner.supporter,body.Get(),program);if !k||tuple==nil||tuple.sort==nil{return false}
   selected=sourceoption.Some(tuple.sort)
  }else{selected=sourceoption.None[Sort]()}
  var sort Sort
  if selected.IsDefined(){sort=selected.Get()}else{sort,k=w.snapSort();if !k||sort==nil{return false}}
  sortPair:=&sourcePredicateSnapMapPair{key,sort}
  // Original complete formalArgs.map, actual name/Identifier then
  // actual converter type/Sort then Var flyweight factory false.
  formals,k:=silver.ScopedSourceSiliconPredicateSnapMapFormals(pred,func(a *silver.LocalVarDecl)(*Var,bool){
   variableModule,k:=w.variableModule();if !k||variableModule==nil{return nil,false}
   identifierModule,k:=w.identifierModule();if !k||identifierModule==nil{return nil,false}
   name:=a.Name();id,k:=w.identifier(identifierModule,name);if !k||id==nil{return nil,false}
   typ:=a.Typ();s,k:=w.toSort(owner.converter,typ);if !k||s==nil{return nil,false}
   v,k:=w.variable(variableModule,id,s,false);return v,k&&sourceVarKnown(v)
  });if !k{return false}
  oldFormal:=owner.formalVarMap;formalPair:=&sourcePredicateSnapMapPair{key,formals}
  nextFormal,k:=oldFormal.Updated(formalPair.key,formalPair.value);if !k{return false};owner.formalVarMap=nextFormal
  oldSnap:=owner.snapMap;nextSnap,k:=oldSnap.Updated(sortPair.key,sortPair.value);if !k{return false};owner.snapMap=nextSnap;return true
 })
}
func sourcePredicateSnapGet(x *PredicateSnapGenerator,predicate *silver.Predicate,w *sourcePredicateSnapEffects)(*sourcePredicateSnapSortPair,bool){
 owner,k:=sourcePredicateSnapFields(x);if !k||!w.known(x){return nil,false}
 receiver:=owner.snapMap
 name,k:=silver.ScopedSourceSiliconPredicateSnapName(predicate);if !k{return nil,false}
 key,k:=w.keyForPredicate(predicate,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
 contains,k:=receiver.Contains(key);if !k{return nil,false}
 if contains{
  receiver:=owner.snapMap
  name,k:=silver.ScopedSourceSiliconPredicateSnapName(predicate);if !k{return nil,false}
  key,k:=w.keyForPredicate(predicate,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
  value,k:=receiver.Apply(key);if !k{return nil,false};sort,k:=value.(Sort);if !k||sort==nil{return nil,false}
  return &sourcePredicateSnapSortPair{sort,true},true
 }
 sort,k:=w.snapSort();if !k||sort==nil{return nil,false};return &sourcePredicateSnapSortPair{sort,false},true
}
func sourcePredicateSnapReset(x *PredicateSnapGenerator)bool{
 owner,k:=sourcePredicateSnapFields(x);if !k{return false}
 if !owner.maps.module()||!owner.maps.canonicalEmpty(){return false};owner.snapMap=scala21318treeseqmap.EmptySourceValueTreeSeqMap()
 if !owner.maps.module()||!owner.maps.canonicalEmpty(){return false};owner.formalVarMap=scala21318treeseqmap.EmptySourceValueTreeSeqMap();return true
}
