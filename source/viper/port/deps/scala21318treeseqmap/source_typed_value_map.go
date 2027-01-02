// Scala 2.13.18 TreeSeqMap selected insertion-order generic key/value
// lower. Typed view of the same erased canonical empty TreeSeqMap.
package scala21318treeseqmap
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceTypedOrder[K any]struct{kind orderingKind;ord int32;key K;prefix,mask int32;left,right *sourceTypedOrder[K]}
func typedTip[K any](ordinal int32,key K)*sourceTypedOrder[K]{return &sourceTypedOrder[K]{kind:orderTip,ord:ordinal,key:key}}
func typedBin[K any](p,m int32,l,r *sourceTypedOrder[K])*sourceTypedOrder[K]{return &sourceTypedOrder[K]{kind:orderBin,prefix:p,mask:m,left:l,right:r}}
func typedJoin[K any](p1 int32,t1 *sourceTypedOrder[K],p2 int32,t2 *sourceTypedOrder[K])*sourceTypedOrder[K]{
 m:=orderBranchMask(p1,p2);p:=orderMask(p1,m);if orderZeroBit(p1,m){return typedBin(p,m,t1,t2)};return typedBin(p,m,t2,t1)
}
// nil is typed logical view of actual generic Ordering.Zero singleton.
func typedAppend[K any](o *sourceTypedOrder[K],ordinal int32,key K)(*sourceTypedOrder[K],bool){
 if o==nil{return typedTip(ordinal,key),true}
 switch o.kind{
 case orderTip:if ordinal==o.ord{return typedTip(ordinal,key),true};return typedJoin(ordinal,typedTip(ordinal,key),o.ord,o),true
 case orderBin:
  p,m,l,r:=o.prefix,o.mask,o.left,o.right
  if !orderHasMatch(ordinal,p,m){return typedJoin(ordinal,typedTip(ordinal,key),p,o),true}
  if orderZeroBit(ordinal,m){return nil,false}
  next,k:=typedAppend(r,ordinal,key);if !k{return nil,false};return typedBin(p,m,l,next),true
 }
 return nil,false
}
type sourceTypedOrderIterator[K any]struct{index int;buffer [33]*sourceTypedOrder[K];zero *ordering;empty *orderingIterator}
func typedOrderIterator[K any](o *sourceTypedOrder[K])(*sourceTypedOrderIterator[K],bool){
 i:=&sourceTypedOrderIterator[K]{zero:orderingZero};if o==nil{i.empty=emptyOrderingIterator;return i,true};if !i.push(o){return nil,false};return i,true
}
func(i *sourceTypedOrderIterator[K])push(o *sourceTypedOrder[K])bool{if o==nil||i.index>=len(i.buffer){return false};i.buffer[i.index]=o;i.index++;return true}
func(i *sourceTypedOrderIterator[K])hasNext()bool{if i.empty!=nil{return i.empty.hasNext()};return i.index>0}
func(i *sourceTypedOrderIterator[K])next()(K,bool){
 var no K
 for{if !i.hasNext(){return no,false};i.index--;o:=i.buffer[i.index];if o==nil{return no,false}
  switch o.kind{case orderBin:if o.left==nil||o.right==nil{return no,false};if o.left.kind==orderTip{if !i.push(o.right){return no,false};return o.left.key,true};if !i.push(o.right)||!i.push(o.left){return no,false}
  case orderTip:return o.key,true
  default:return no,false}
 }
}
type sourceTypedValueBinding[V any]struct{ordinal int32;value V}
type sourceTypedTreeSeqOwner[K,V any]struct{self *sourceTypedTreeSeqOwner[K,V];ordering *sourceTypedOrder[K];zero *ordering;mapping scalachamp.Map[K,*sourceTypedValueBinding[V]];ordinal int32}
type SourceTypedTreeSeqMap[K,V any]struct{empty *ConfigTreeSeqMap;owner *sourceTypedTreeSeqOwner[K,V];ops *scalachamp.MapOps[K,*sourceTypedValueBinding[V]]}
func NewEmptySourceTypedTreeSeqMap[K,V any](keys *scalachamp.Ops[K])(SourceTypedTreeSeqMap[K,V],bool){
 var no SourceTypedTreeSeqMap[K,V];ops,k:=scalachamp.NewMapOps(keys,func(a,b *sourceTypedValueBinding[V])(bool,bool){return a==b,a!=nil&&b!=nil});if !k{return no,false}
 return SourceTypedTreeSeqMap[K,V]{empty:emptyConfigMap,ops:ops},true
}
func(m SourceTypedTreeSeqMap[K,V]) fields()(*sourceTypedOrder[K],scalachamp.Map[K,*sourceTypedValueBinding[V]],int32,bool){
 var no scalachamp.Map[K,*sourceTypedValueBinding[V]]
 if m.owner==nil{if m.empty!=emptyConfigMap||!m.empty.valid()||m.ops==nil{return nil,no,0,false};mapping,k:=scalachamp.EmptyMap(m.ops,scalachamp.HashMapFactory);return nil,mapping,0,k}
 o:=m.owner;if m.empty!=nil||m.ops==nil||o.self!=o||o.zero!=orderingZero||!o.mapping.Valid()||(o.ordering==nil)!=(o.mapping.Len()==0){return nil,no,0,false};return o.ordering,o.mapping,o.ordinal,true
}
func(m SourceTypedTreeSeqMap[K,V])Known()bool{_,_,_,k:=m.fields();return k}
func(m SourceTypedTreeSeqMap[K,V])Size()(int,bool){_,mapping,_,k:=m.fields();if !k{return 0,false};return mapping.Len(),true}
type SourceTypedTreeSeqPair[K,V any]struct{Key K;Value V}
func(m SourceTypedTreeSeqMap[K,V])ConcatPairs(pairs sourcewriterlist.List[*SourceTypedTreeSeqPair[K,V]],equal func(V,V)(bool,bool))(SourceTypedTreeSeqMap[K,V],bool){
 var no SourceTypedTreeSeqMap[K,V];ong,mng,ord,k:=m.fields();if !k||!pairs.Known()||equal==nil{return no,false}
 ord=increment(ord)
 it,k:=sourcewriterlist.NewSourceListIterator(pairs);if !k{return no,false}
 for{more,k:=it.HasNext();if !k{return no,false};if !more{break};pair,k:=it.Next();if !k{return no,false};ong,mng,ord,k=sourceTypedConcatOne(ong,mng,ord,pair,equal);if !k{return no,false}}
 return sourceTypedConcatResult(m,ong,mng,ord)
}
func sourceTypedConcatOne[K,V any](ong *sourceTypedOrder[K],mng scalachamp.Map[K,*sourceTypedValueBinding[V]],ord int32,pair *SourceTypedTreeSeqPair[K,V],equal func(V,V)(bool,bool))(*sourceTypedOrder[K],scalachamp.Map[K,*sourceTypedValueBinding[V]],int32,bool){
 if pair==nil{return ong,mng,ord,false};key,v2:=pair.Key,pair.Value
 binding,found,k:=mng.Get(key);if !k{return ong,mng,ord,false}
 opt:=sourceoption.None[*sourceTypedValueBinding[V]]();if found{if binding==nil{return ong,mng,ord,false};opt=sourceoption.Some(binding)}
 if opt.IsDefined(){old:=opt.Get();same,k:=equal(old.value,v2);if !k{return ong,mng,ord,false};if !same{mng,k=mng.Updated(key,&sourceTypedValueBinding[V]{old.ordinal,v2});if !k{return ong,mng,ord,false}}}else{
  mng,k=mng.Updated(key,&sourceTypedValueBinding[V]{ord,v2});if !k{return ong,mng,ord,false};ong,k=typedAppend(ong,ord,key);if !k{return ong,mng,ord,false};ord=increment(ord)
 }
 return ong,mng,ord,true
}
func sourceTypedConcatResult[K,V any](m SourceTypedTreeSeqMap[K,V],ong *sourceTypedOrder[K],mng scalachamp.Map[K,*sourceTypedValueBinding[V]],ord int32)(SourceTypedTreeSeqMap[K,V],bool){
 o:=&sourceTypedTreeSeqOwner[K,V]{ordering:ong,zero:orderingZero,mapping:mng,ordinal:ord};o.self=o;return SourceTypedTreeSeqMap[K,V]{owner:o,ops:m.ops},true
}
func(m SourceTypedTreeSeqMap[K,V])ConcatVectorPairs(pairs sourcewritervec.SourceWriterEffectVector[*SourceTypedTreeSeqPair[K,V]],equal func(V,V)(bool,bool))(SourceTypedTreeSeqMap[K,V],bool){
 var no SourceTypedTreeSeqMap[K,V];ong,mng,ord,k:=m.fields();if !k||!pairs.Known()||equal==nil{return no,false};ord=increment(ord)
 it,k:=sourcewritervec.NewSourceFittingVectorIterator(pairs);if !k{return no,false}
 for{more,k:=it.HasNext();if !k{return no,false};if !more{break};pair,k:=it.Next();if !k{return no,false};ong,mng,ord,k=sourceTypedConcatOne(ong,mng,ord,pair,equal);if !k{return no,false}}
 return sourceTypedConcatResult(m,ong,mng,ord)
}
type SourceTypedTreeSeqIterator[K,V any]struct{self *SourceTypedTreeSeqIterator[K,V];mapping scalachamp.Map[K,*sourceTypedValueBinding[V]];iter *sourceTypedOrderIterator[K]}
func(m SourceTypedTreeSeqMap[K,V])Iterator()(*SourceTypedTreeSeqIterator[K,V],bool){
 ong,mapping,_,k:=m.fields();if !k{return nil,false};iter,k:=typedOrderIterator(ong);if !k{return nil,false};i:=&SourceTypedTreeSeqIterator[K,V]{mapping:mapping,iter:iter};i.self=i;return i,true
}
func(i *SourceTypedTreeSeqIterator[K,V])HasNext()(bool,bool){if i==nil||i.self!=i||i.iter==nil{return false,false};return i.iter.hasNext(),true}
func(i *SourceTypedTreeSeqIterator[K,V])Next()(*SourceTypedTreeSeqPair[K,V],bool){
 if i==nil||i.self!=i||i.iter==nil{return nil,false};key,k:=i.iter.next();if !k{return nil,false};binding,k:=i.mapping.ApplyQualified(key);if !k||binding==nil{return nil,false};return &SourceTypedTreeSeqPair[K,V]{Key:key,Value:binding.value},true
}
func(m SourceTypedTreeSeqMap[K,V])ValuesList()(sourcewriterlist.List[V],bool){
 size,k:=m.Size();if !k{return sourcewriterlist.List[V]{},false};if size==0{return sourcewriterlist.Nil[V](),true}
 i,k:=m.Iterator();if !k{return sourcewriterlist.List[V]{},false}
 return sourcewriterlist.FromIteratorQualified(func()(V,bool,bool){var no V;more,k:=i.HasNext();if !k||!more{return no,false,k};pair,k:=i.Next();if !k{return no,false,false};return pair.Value,true,true})
}
// Actual fresh Map.values Iterable wrapper retaining map, then independent
// valuesIterator with original binding tuple and value extraction.
type SourceTypedTreeSeqValuesView[K,V any]struct{self *SourceTypedTreeSeqValuesView[K,V];mapping SourceTypedTreeSeqMap[K,V]}
func(m SourceTypedTreeSeqMap[K,V])ValuesView()(*SourceTypedTreeSeqValuesView[K,V],bool){
 if !m.Known(){return nil,false};v:=&SourceTypedTreeSeqValuesView[K,V]{mapping:m};v.self=v;return v,true
}
type SourceTypedTreeSeqValueIterator[K,V any]struct{iter *SourceTypedTreeSeqIterator[K,V]}
func(v *SourceTypedTreeSeqValuesView[K,V])Iterator()(*SourceTypedTreeSeqValueIterator[K,V],bool){
 if v==nil||v.self!=v{return nil,false};i,k:=v.mapping.Iterator();if !k{return nil,false};return &SourceTypedTreeSeqValueIterator[K,V]{i},true
}
func(i *SourceTypedTreeSeqValueIterator[K,V])HasNext()(bool,bool){if i==nil||i.iter==nil{return false,false};return i.iter.HasNext()}
func(i *SourceTypedTreeSeqValueIterator[K,V])Next()(V,bool){var no V;if i==nil||i.iter==nil{return no,false};p,k:=i.iter.Next();if !k{return no,false};return p.Value,true}
// Original generic Map.values.toSeq, selected immutable Seq/List factory.
func(v *SourceTypedTreeSeqValuesView[K,V])ToSeq()(sourcewriterlist.List[V],bool){
 if v==nil||v.self!=v{return sourcewriterlist.List[V]{},false};size,k:=v.mapping.Size();if !k{return sourcewriterlist.List[V]{},false};if size==0{return sourcewriterlist.Nil[V](),true}
 it,k:=v.Iterator();if !k{return sourcewriterlist.List[V]{},false}
 return sourcewriterlist.FromIteratorQualified(func()(V,bool,bool){var no V;more,k:=it.HasNext();if !k||!more{return no,false,k};value,k:=it.Next();return value,k,k})
}

// Original concrete TreeSeqMap.contains delegates directly to mapping.
func(m SourceTypedTreeSeqMap[K,V])Contains(key K)(bool,bool){
 _,mapping,_,k:=m.fields();if !k{return false,false};return mapping.Contains(key)
}
