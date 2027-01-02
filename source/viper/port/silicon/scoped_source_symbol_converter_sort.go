// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SymbolConverter.scala DefaultSymbolConverter.toSort selected
// stable atomic and primary collection type constructors.
package silicon
import "gobra-direct/viper/silver"
type sourceSymbolConverterOwner struct{self *DefaultSymbolConverterImpl;base *DefaultSymbolConverterBase}
type sourceSymbolSortFactory struct{
 self *sourceSymbolSortFactory
 converter *DefaultSymbolConverterImpl
 modules *sourceAtomicSortModuleWitness
 atomic func(string)(Sort,bool)
 collection func(string,Sort,Sort)(Sort,bool)
}
func sourceNewDefaultSymbolConverter()(*DefaultSymbolConverterImpl,bool){
 x:=&DefaultSymbolConverterImpl{};x.InitSelf(x)
 x.sourceConverter=&sourceSymbolConverterOwner{x,&x.DefaultSymbolConverterBase}
 return x,true
}
func(w *sourceSymbolSortFactory)known(c *DefaultSymbolConverterImpl)bool{return c!=nil&&c.Self()==c&&c.sourceConverter!=nil&&c.sourceConverter.self==c&&c.sourceConverter.base==&c.DefaultSymbolConverterBase&&w!=nil&&w.self==w&&w.converter==c&&w.atomic!=nil&&w.collection!=nil}
func sourceSymbolStableTypeEqual(original,typ silver.Type)(bool,bool){
 if embedded,k:=typ.(*ViperEmbedding);k{
  if !sourceViperEmbeddingKnown(embedded){return false,false}
  // Original stable singleton case-object equality rejects a
  // distinct concrete embedding class without reading its fields.
  if same,k:=silver.SourceTypeEqual(original,original);!k||!same{return false,false}
  return false,true
 }
 return silver.SourceTypeEqual(original,typ)
}
func sourceSymbolConverterToSort(c *DefaultSymbolConverterImpl,typ silver.Type,w *sourceSymbolSortFactory)(Sort,bool){
 if !w.known(c)||typ==nil{return nil,false}
 return sourceSymbolConverterSortBody(typ,w.atomic,w.collection,func(t silver.Type)(Sort,bool){return sourceSymbolConverterToSort(c,t,w)})
}
// Original selected DefaultSymbolConverter.toSort body, with actual
// virtual recursive dispatch supplied by qualified concrete receiver.
func sourceSymbolConverterSortBody(typ silver.Type,atomic func(string)(Sort,bool),collection func(string,Sort,Sort)(Sort,bool),recur func(silver.Type)(Sort,bool))(Sort,bool){
 if typ==nil||atomic==nil||collection==nil||recur==nil{return nil,false}
 // Original stable-id patterns, stable receiver on the left, in order.
 for _,entry:=range []struct{original silver.Type;name string}{{silver.Bool,"Bool"},{silver.Int,"Int"},{silver.Perm,"Perm"},{silver.Ref,"Ref"}}{
  same,k:=sourceSymbolStableTypeEqual(entry.original,typ);if !k{return nil,false};if same{sort,k:=atomic(entry.name);return sort,k&&sort!=nil}
 }
 // Selected actual concrete type owner known via existing retained
 // source tag and actual primary fields. Recursion dispatches same
 // concrete source receiver callback, preserving virtual override.
 // Actual known embedding is disjoint from all intervening concrete
 // collection/Domain/Backend pattern types; retain embedded sort.
 if embedded,k:=typ.(*ViperEmbedding);k{if !sourceViperEmbeddingKnown(embedded){return nil,false};return embedded.sourceEmbedded.embeddedSort,true}
 if _,k:=silver.SourceMeasureTypeFieldsOf(typ);!k{return nil,false}
 switch t:=typ.(type){
 case *silver.SeqType:
  a,k:=recur(t.ElementType());if !k{return nil,false};sort,k:=collection("Seq",a,nil);return sort,k&&sort!=nil
 case *silver.SetType:
  a,k:=recur(t.ElementType());if !k{return nil,false};sort,k:=collection("Set",a,nil);return sort,k&&sort!=nil
 case *silver.MultisetType:
  a,k:=recur(t.ElementType());if !k{return nil,false};sort,k:=collection("Multiset",a,nil);return sort,k&&sort!=nil
 case *silver.MapType:
  key,value:=t.KeyType(),t.ValueType();a,k:=recur(key);if !k{return nil,false}
  b,k:=recur(value);if !k{return nil,false};sort,k:=collection("Map",a,b);return sort,k&&sort!=nil
 case *silver.DomainType:
  name,k:=silver.ScopedSourceSiliconDomainSortName(t);if !k{return nil,false}
  id,k:=sourceNewSimpleIdentifier(name);if !k{return nil,false};return sourceNewNamedSort("UserSort",id)
 case *silver.BackendType:
  name,k:=silver.ScopedSourceSiliconBackendSortName(t);if !k{return nil,false}
  id,k:=sourceNewSimpleIdentifier(name);if !k{return nil,false};return sourceNewNamedSort("SMTSort",id)
 }
 return nil,false // error branches held
}

func sourceNewSymbolSortFactory(c *DefaultSymbolConverterImpl,modules *sourceAtomicSortModuleWitness)(*sourceSymbolSortFactory,bool){
 if c==nil||modules==nil||modules.self!=modules||modules.access==nil{return nil,false}
 w:=&sourceSymbolSortFactory{converter:c,modules:modules,
  atomic:func(kind string)(Sort,bool){return sourceAtomicSort(kind,modules)},
  collection:sourceNewCollectionSort,
 };w.self=w;return w,w.known(c)
}
