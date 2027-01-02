// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original PredicateInstancePlugin.scala58–78 ListMap[String,Function]
// and Scala2.13.18 ListMap/Map values iterator.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourcePredicateInstanceFunctionMap struct{empty bool;key string;value *Function;init *sourcePredicateInstanceFunctionMap}
var sourceEmptyPIFunctionMap=&sourcePredicateInstanceFunctionMap{empty:true}
func sourcePIFunctionMapGet(m *sourcePredicateInstanceFunctionMap,key string)(sourceoption.Option[*Function],bool){
 no:=sourceoption.None[*Function]()
 if m==nil{return no,false}
 for cur:=m;cur!=sourceEmptyPIFunctionMap;cur=cur.init{
   if cur==nil||cur.empty||cur.value==nil{return no,false}
   same,k:=SourceCauseStringEqual(key,cur.key);if !k{return no,false}
   if same{return sourceoption.Some(cur.value),true}
 }
 return no,true
}
func sourcePIFunctionMapUpdatedMissing(m *sourcePredicateInstanceFunctionMap,key string,value *Function)(*sourcePredicateInstanceFunctionMap,bool){
 if m==nil||!sourcePureFunctionNodeOwned(value){return nil,false}
 // Original independent updated search after get None; no new Some.
 if m!=sourceEmptyPIFunctionMap{
   for cur:=m;cur!=sourceEmptyPIFunctionMap;cur=cur.init{
      if cur==nil||cur.empty||cur.value==nil{return nil,false}
      same,k:=SourceCauseStringEqual(key,cur.key);if !k||same{return nil,false} // replacement path held
   }
 }
 return &sourcePredicateInstanceFunctionMap{key:key,value:value,init:m},true
}
type sourcePIFunctionMapBinding struct{key string;value *Function}
type sourcePIFunctionMapValuesView struct{mapOwner *sourcePredicateInstanceFunctionMap}
func(v *sourcePIFunctionMapValuesView)iterator()(func()(*Function,bool,bool),bool){
 if v==nil||v.mapOwner==nil{return nil,false}
 pairs:=sourcewriterlist.Nil[*sourcePIFunctionMapBinding]()
 // Original ListMap.iterator builds all fresh Tuple2 from newest-first
 // and conses them, so subsequent valuesIterator pulls insertion order.
 for cur:=v.mapOwner;cur!=sourceEmptyPIFunctionMap;cur=cur.init{
   if cur==nil||cur.empty||cur.value==nil{return nil,false}
   pairs=sourcewriterlist.Cons(&sourcePIFunctionMapBinding{cur.key,cur.value},pairs)
 }
 return func()(*Function,bool,bool){
   if pairs.IsEmpty(){return nil,false,true}
   pair:=sourcewriterlist.Head(pairs);pairs=sourcewriterlist.DropOne(pairs)
   return pair.value,true,true
 },true
}
func sourceAppendPIFunctionValues(existing sourcewriterlist.List[*Function],m *sourcePredicateInstanceFunctionMap)(sourcewriterlist.List[*Function],bool){
 if !existing.Known()||m==nil{return sourcewriterlist.List[*Function]{},false}
 view:=&sourcePIFunctionMapValuesView{m}
 rest:=existing
 var suffix func()(*Function,bool,bool)
 // Original List ++ non-List Iterable strict builder consumes entire
 // existing List, then values view actual iterator, even when empty.
 return sourcewriterlist.FromIteratorQualified(func()(*Function,bool,bool){
   if !rest.IsEmpty(){x:=sourcewriterlist.Head(rest);rest=sourcewriterlist.DropOne(rest);return x,true,true}
   if suffix==nil{var k bool;suffix,k=view.iterator();if !k{return nil,false,false}}
   return suffix()
 })
}
