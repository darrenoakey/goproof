// Scala 2.13.18 TreeSeqMap actual concat and value iteration.
package scala21318treeseqmap
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type SourceValueTreeSeqPair struct{key SourceTreeSeqKey;value any}
func NewSourceValueTreeSeqPair(key SourceTreeSeqKey,value any)(*SourceValueTreeSeqPair,bool){if !key.valid()||value==nil{return nil,false};return &SourceValueTreeSeqPair{key,value},true}
func(m SourceValueTreeSeqMap)Size()(int,bool){_,mapping,_,k:=m.fields();if !k{return 0,false};return mapping.Len(),true}
func(m SourceValueTreeSeqMap)ConcatPairs(items sourcewriterlist.List[*SourceValueTreeSeqPair],equal func(any,any)(bool,bool))(SourceValueTreeSeqMap,bool){
 var no SourceValueTreeSeqMap;ong,mng,ord,k:=m.fields();if !k||!items.Known()||equal==nil{return no,false};ord=increment(ord)
 // Actual suffix iterator; original fresh TreeSeqMap even if suffix empty.
 it,k:=sourcewriterlist.NewSourceListIterator(items);if !k{return no,false}
 for{
  more,k:=it.HasNext();if !k{return no,false};if !more{break}
  pair,k:=it.Next();if !k||pair==nil||!pair.key.valid()||pair.value==nil{return no,false};key,v2:=pair.key,pair.value
  binding,found,k:=mng.Get(key);if !k{return no,false}
  opt:=sourceoption.None[*sourceValueTreeSeqBinding]();if found{if binding==nil{return no,false};opt=sourceoption.Some(binding)}
  if opt.IsDefined(){
   old:=opt.Get(); // selected insertion ordering, original stored value != v2
   same,k:=equal(old.value,v2);if !k{return no,false};if !same{mng,k=mng.Updated(key,&sourceValueTreeSeqBinding{old.ordinal,v2});if !k{return no,false}}
  }else{
   mng,k=mng.Updated(key,&sourceValueTreeSeqBinding{ord,v2});if !k{return no,false};ong=ong.append(ord,key);ord=increment(ord)
  }
 }
 owner:=&sourceValueTreeSeqOwner{ordering:ong,mapping:mng,ordinal:ord};owner.self=owner;return SourceValueTreeSeqMap{positive:owner},true
}
type SourceValueTreeSeqValues struct{self *SourceValueTreeSeqValues;mapping scalachamp.Map[sourceString,*sourceValueTreeSeqBinding];iter *orderingIterator}
func(m SourceValueTreeSeqMap)ValuesIterator()(*SourceValueTreeSeqValues,bool){
 ordering,mapping,_,k:=m.fields();if !k{return nil,false};i:=&SourceValueTreeSeqValues{mapping:mapping,iter:ordering.iterator()};i.self=i;return i,true
}
func(i *SourceValueTreeSeqValues)HasNext()(bool,bool){if i==nil||i.self!=i||i.iter==nil{return false,false};return i.iter.hasNext(),true}
func(i *SourceValueTreeSeqValues)Next()(any,bool){
 if i==nil||i.self!=i||i.iter==nil||!i.iter.hasNext(){return nil,false}
 key:=i.iter.next();stored,k:=i.mapping.ApplyQualified(key);if !k||stored==nil{return nil,false}
 // Original binding copies tuple(_1=key), then valuesIterator takes _2.
 pair:=&SourceValueTreeSeqPair{key,stored.value};return pair.value,true
}
// Actual Map.values generic Iterable wrapper followed by a selected
// strict immutable Iterable/List.map; View.Map knownSize 0 skips iterator.
func SourceValueTreeSeqMapValuesMap[A any](m SourceValueTreeSeqMap,f func(any)(A,bool))(sourcewriterlist.List[A],bool){
 size,k:=m.Size();if !k||f==nil{return sourcewriterlist.List[A]{},false};if size==0{return sourcewriterlist.Nil[A](),true}
 it,k:=m.ValuesIterator();if !k{return sourcewriterlist.List[A]{},false}
 return sourcewriterlist.FromIteratorQualified(func()(A,bool,bool){
  var zero A;more,k:=it.HasNext();if !k||!more{return zero,false,k}
  value,k:=it.Next();if !k{return zero,false,false};v,k:=f(value);return v,k,k
 })
}
