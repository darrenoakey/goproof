// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Selected actual InsertionOrderedSet[Sort] and VectorMap append-only paths.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec")
type sourceSortVectorMapValue struct{slot int;unit struct{}}
type sourceSortVectorMap struct{
 self *sourceSortVectorMap
 fields sourcewritervec.SourceWriterEffectVector[Sort]
 underlying scalachamp.Map[Sort,*sourceSortVectorMapValue]
 size,dropped int
}
func sourceSortVectorMapKnown(m *sourceSortVectorMap)bool{return m!=nil&&m.self==m&&m.fields.Known()&&m.underlying.Valid()&&m.underlying.Factory()==scalachamp.HashMapFactory&&m.dropped==0&&m.size==m.underlying.Len()&&m.size==m.fields.Len()}
func sourceNewSortVectorMap(fields sourcewritervec.SourceWriterEffectVector[Sort],underlying scalachamp.Map[Sort,*sourceSortVectorMapValue])(*sourceSortVectorMap,bool){
 m:=&sourceSortVectorMap{fields:fields,underlying:underlying,size:underlying.Len()};m.self=m;return m,sourceSortVectorMapKnown(m)
}
func(m *sourceSortVectorMap)updated(key Sort)(*sourceSortVectorMap,bool){
 if !sourceSortVectorMapKnown(m)||!sourceSortKnown(key){return nil,false}
 // Original underlying.get then actual Some/None, distinct from preceding contains.
 value,found,k:=m.underlying.Get(key);if !k{return nil,false};opt:=sourceoption.None[*sourceSortVectorMapValue]();if found{if value==nil{return nil,false};opt=sourceoption.Some(value)}
 if opt.IsDefined(){v:=opt.Get();entry:=&sourceSortVectorMapValue{slot:v.slot};u,k:=m.underlying.Updated(key,entry);if !k{return nil,false};return sourceNewSortVectorMap(m.fields,u)}
 fields,k:=sourcewritervec.AppendOne(m.fields,key);if !k{return nil,false}
 entry:=&sourceSortVectorMapValue{slot:m.fields.Len()+m.dropped};underlying,k:=m.underlying.Updated(key,entry);if !k{return nil,false};return sourceNewSortVectorMap(fields,underlying)
}
type sourceSortVectorMapField struct{slot int;key Sort}
type sourceSortVectorMapTuple struct{key Sort;unit struct{}}
type sourceSortVectorMapIterator struct{m *sourceSortVectorMap;fieldsLength,slot int;key Sort}
func(i *sourceSortVectorMapIterator)advance()bool{
 next:=i.slot+1
 if next>=i.fieldsLength{i.slot=i.fieldsLength;i.key=nil;return true}
 // Selected append-only VectorMap, no Tombstone.
 field:=&sourceSortVectorMapField{slot:next,key:i.m.fields.At(next)}
 if !sourceSortKnown(field.key){return false};i.slot=field.slot;i.key=field.key;return true
}
func(i *sourceSortVectorMapIterator)hasNext()bool{return i.slot<i.fieldsLength}
func(i *sourceSortVectorMapIterator)next()(*sourceSortVectorMapTuple,bool){
 if !i.hasNext(){return nil,false}
 value,k:=i.m.underlying.ApplyQualified(i.key);if !k||value==nil{return nil,false}
 tuple:=&sourceSortVectorMapTuple{key:i.key,unit:value.unit};if !i.advance(){return nil,false};return tuple,true
}
type sourceSortVectorMapKeysIterator struct{iter *sourceSortVectorMapIterator}
func sourceNewSortVectorMapKeys(m *sourceSortVectorMap)(*sourceSortVectorMapKeysIterator,bool){
 if !sourceSortVectorMapKnown(m){return nil,false}
 i:=&sourceSortVectorMapIterator{m:m,fieldsLength:m.fields.Len(),slot:-1};if !i.advance(){return nil,false}
 return &sourceSortVectorMapKeysIterator{iter:i},true
}
func(i *sourceSortVectorMapKeysIterator)hasNext()bool{return i.iter.hasNext()}
func(i *sourceSortVectorMapKeysIterator)next()(Sort,bool){v,k:=i.iter.next();if !k{return nil,false};return v.key,true}
type sourceInsertionOrderedSortSet struct{self *sourceInsertionOrderedSortSet;elements *sourceSortVectorMap}
func sourceInsertionOrderedSortSetKnown(x *sourceInsertionOrderedSortSet)bool{return x!=nil&&x.self==x&&sourceSortVectorMapKnown(x.elements)}
type sourceInsertionOrderedSortModuleWitness struct{self *sourceInsertionOrderedSortModuleWitness;access func(string)bool;empty *sourceInsertionOrderedSortSet}
func sourceInsertionOrderedSortEmpty(w *sourceInsertionOrderedSortModuleWitness)(*sourceInsertionOrderedSortSet,bool){
 if w==nil||w.self!=w||w.access==nil||!w.access("InsertionOrderedSet$"){return nil,false}
 if w.empty!=nil{return w.empty,sourceInsertionOrderedSortSetKnown(w.empty)&&w.empty.elements.size==0}
 // Original VectorMap canonical empty, fields Vector.empty and underlying HashMap.empty.
 if !w.access("VectorMap$")||!w.access("Vector$") {return nil,false}
 fields:=sourcewritervec.EmptySourceVector[Sort]();if !w.access("HashMap$"){return nil,false}
 keys,k:=scalachamp.NewOps(sourceSortHash,sourceSortEqual,func(a,b Sort)(bool,bool){if !sourceSortKnown(a)||!sourceSortKnown(b){return false,false};return a==b,true});if !k{return nil,false}
 ops,k:=scalachamp.NewMapOps(keys,func(a,b *sourceSortVectorMapValue)(bool,bool){return a==b,a!=nil&&b!=nil});if !k{return nil,false}
 underlying,k:=scalachamp.EmptyMap(ops,scalachamp.HashMapFactory);if !k{return nil,false}
 m,k:=sourceNewSortVectorMap(fields,underlying);if !k{return nil,false}
 x:=&sourceInsertionOrderedSortSet{elements:m};x.self=x;w.empty=x;return x,true
}
func(x *sourceInsertionOrderedSortSet)incl(elem Sort)(*sourceInsertionOrderedSortSet,bool){
 if !sourceInsertionOrderedSortSetKnown(x)||!sourceSortKnown(elem){return nil,false}
 present,k:=x.elements.underlying.Contains(elem);if !k{return nil,false};if present{return x,true}
 m,k:=x.elements.updated(elem);if !k{return nil,false};y:=&sourceInsertionOrderedSortSet{elements:m};y.self=y;return y,true
}
func(x *sourceInsertionOrderedSortSet)foreach(f func(Sort)bool)bool{
 if !sourceInsertionOrderedSortSetKnown(x)||f==nil{return false}
 it,k:=sourceNewSortVectorMapKeys(x.elements);if !k{return false}
 for it.hasNext(){v,k:=it.next();if !k||!f(v){return false}}
 return true
}
// Original immutable StrictOptimizedSetOps.concat uses receiver and
// one actual right iterator; duplicate incl retains exact receiver.
func sourceInsertionOrderedSortConcat(a,b *sourceInsertionOrderedSortSet)(*sourceInsertionOrderedSortSet,bool){
 if !sourceInsertionOrderedSortSetKnown(a)||!sourceInsertionOrderedSortSetKnown(b){return nil,false}
 result:=a;it,k:=sourceNewSortVectorMapKeys(b.elements);if !k{return nil,false}
 for it.hasNext(){key,k:=it.next();if !k{return nil,false};result,k=result.incl(key);if !k{return nil,false}}
 return result,true
}
