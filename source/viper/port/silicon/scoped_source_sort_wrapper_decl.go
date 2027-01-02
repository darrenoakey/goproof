// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala SortWrapperDecl class and selected false flyweight factory.
package silicon
import "gobra-direct/viper/silver"
type sourceSortWrapperDeclArguments struct{from,to Sort}
type sourceSortWrapperDeclOwner struct{self *SortWrapperDecl;id Identifier;members *sourceSortWrapperDeclArguments}
func sourceActualCreateSortWrapperDecl(args *sourceSortWrapperDeclArguments,w *sourceSortWrapperIdEffects)(*SortWrapperDecl,bool){
 if args==nil||!sourceSortKnown(args.from)||!sourceSortKnown(args.to)||!w.known(){return nil,false}
 x:=&SortWrapperDecl{from:args.from,to:args.to}
 // Original eager id val BEFORE independent equalityDefiningMembers tuple.
 id,k:=sourceSortWrapperIdentifier(args.from,args.to,w);if !k{return nil,false}
 members:=&sourceSortWrapperDeclArguments{args.from,args.to};x.initCF(x,members);x.sourceWrapper=&sourceSortWrapperDeclOwner{x,id,members};return x,sourceSortWrapperDeclKnown(x)
}
func sourceSortWrapperDeclKnown(x *SortWrapperDecl)bool{
 if x==nil||x.sourceWrapper==nil{return false};o:=x.sourceWrapper
 if o.self!=x||o.members==nil||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=o.members||o.members.from!=x.from||o.members.to!=x.to||!sourceSortKnown(x.from)||!sourceSortKnown(x.to){return false}
 id,k:=o.id.(*SortBasedIdentifier);return k&&sourceSortBasedIdentifierKnown(id)&&id.template=="$SortWrappers.%sTo%s"&&id.sourceSortBased.sorts.Len()==2&&id.sourceSortBased.sorts.Head()==x.from&&id.sourceSortBased.sorts.DropOne().Head()==x.to
}
func(x *SortWrapperDecl)requireSourceWrapper(){if !sourceSortWrapperDeclKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortWrapperDecl owner unavailable"})}}
func(x *SortWrapperDecl)requireOrdinaryWrapper(){if x.sourceWrapper!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortWrapperDecl native product/equality held"})}}
type sourceSortWrapperModuleWitness struct{
 self *sourceSortWrapperModuleWitness;id *sourceSortWrapperIdEffects;poolEffects *sourceTrieCtorEffects
 access func(*SortWrapperDeclObjT)(firstInitialization,known bool)
 useFlyweight func()(bool,bool)
}
func(w *sourceSortWrapperModuleWitness)known()bool{return w!=nil&&w.self==w&&w.id.known()&&w.poolEffects.known()&&w.access!=nil&&w.useFlyweight!=nil}
type sourceSortWrapperModuleOwner struct{self *SortWrapperDeclObjT;witness *sourceSortWrapperModuleWitness;pool *sourceVarTrieMap}
func sourceSortWrapperModuleKnown(x *SortWrapperDeclObjT,w *sourceSortWrapperModuleWitness)bool{
 if x==nil||x!=SortWrapperDeclObj||!w.known()||x.sourceModule==nil{return false};o:=x.sourceModule
 return o.self==x&&o.witness==w&&o.pool!=nil&&o.pool.effects==w.poolEffects&&sourceVarTrieMapInitiallyKnown(o.pool)
}
func sourceSortWrapperModule(w *sourceSortWrapperModuleWitness)(*SortWrapperDeclObjT,bool){
 if !w.known(){return nil,false};x:=SortWrapperDeclObj;first,k:=w.access(x);if !k{return nil,false}
 if first{if x.sourceModule!=nil{return nil,false};pool,k:=sourceNewVarTrieMap(w.poolEffects);if !k{return nil,false};x.sourceModule=&sourceSortWrapperModuleOwner{x,w,pool}}
 return x,sourceSortWrapperModuleKnown(x,w)
}
func sourceSortWrapperApply(x *SortWrapperDeclObjT,from,to Sort,w *sourceSortWrapperModuleWitness)(*SortWrapperDecl,bool){
 if !sourceSortWrapperModuleKnown(x,w){return nil,false};args:=&sourceSortWrapperDeclArguments{from,to}
 fly,k:=w.useFlyweight();if !k||fly{return nil,false} // actual concurrent pool getOrElseUpdate held
 return sourceActualCreateSortWrapperDecl(args,w.id)
}
func(x *SortWrapperDeclObjT)requireOrdinarySortWrapperModule(){if x.sourceModule!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortWrapperDecl module native pool held"})}}
func sourceNativeWrapperSorts(from,to Sort){if sourceSortMarked(from)||sourceSortMarked(to){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortWrapperDecl native constructor held"})}}
