// Scala 2.13.18 TreeSeqMap.scala81–107,136,162, mapped actual
// String-key insertion family. EPFL and Lightbend Apache License 2.0.
// Generic values erased in actual Tuple2 binding, no value inference.
package scala21318treeseqmap
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption")
// No constructor from arbitrary text: actual retained original String
// occurrence is mandatory. Existing witnessed ConfigPair offers view.
type SourceTreeSeqKey = sourceString
func(p *ConfigPair)SourceKey()(SourceTreeSeqKey,bool){if !p.valid(){return SourceTreeSeqKey{},false};return p.key,true}
type sourceValueTreeSeqBinding struct{ordinal int32;value any}
var sourceValueTreeSeqOps=func()*scalachamp.MapOps[sourceString,*sourceValueTreeSeqBinding]{
 ops,k:=scalachamp.NewMapOps(sourceStringOps,func(a,b *sourceValueTreeSeqBinding)(bool,bool){return a==b,a!=nil&&b!=nil})
 if !k{panic(OrderingUnavailable{"source erased TreeSeqMap binding law"})};return ops
}()
type sourceValueTreeSeqOwner struct{
 self *sourceValueTreeSeqOwner
 ordering *ordering
 mapping scalachamp.Map[sourceString,*sourceValueTreeSeqBinding]
 ordinal int32
}
// Empty actual TreeSeqMap singleton is the existing emptyConfigMap
// across erased covariant value views. The typed logical CHAMP view
// retains the same canonical empty representation (nil root).
type SourceValueTreeSeqMap struct{empty *ConfigTreeSeqMap;positive *sourceValueTreeSeqOwner}
func EmptySourceValueTreeSeqMap()SourceValueTreeSeqMap{return SourceValueTreeSeqMap{empty:emptyConfigMap}}
func(m SourceValueTreeSeqMap)fields()(*ordering,scalachamp.Map[sourceString,*sourceValueTreeSeqBinding],int32,bool){
 var no scalachamp.Map[sourceString,*sourceValueTreeSeqBinding]
 if m.positive==nil{
  if m.empty!=emptyConfigMap||!m.empty.valid(){return nil,no,0,false}
  mapping,k:=scalachamp.EmptyMap(sourceValueTreeSeqOps,scalachamp.HashMapFactory);return m.empty.ordering,mapping,m.empty.ordinal,k
 }
 p:=m.positive;if m.empty!=nil||p.self!=p||p.ordering==nil||!p.mapping.Valid(){return nil,no,0,false}
 return p.ordering,p.mapping,p.ordinal,true
}
func(m SourceValueTreeSeqMap)Known()bool{_,_,_,k:=m.fields();return k}
func(m SourceValueTreeSeqMap)Contains(key SourceTreeSeqKey)(bool,bool){
 _,mapping,_,k:=m.fields();if !k||!key.valid(){return false,false};return mapping.Contains(key)
}
func(m SourceValueTreeSeqMap)Get(key SourceTreeSeqKey)(sourceoption.Option[any],bool){
 var no sourceoption.Option[any];_,mapping,_,k:=m.fields();if !k||!key.valid(){return no,false}
 binding,found,k:=mapping.Get(key);if !k{return no,false}
 // Original mapping.get(key).map(value), actual Some binding then
 // independent Some value when defined, canonical None otherwise.
 var selected sourceoption.Option[*sourceValueTreeSeqBinding]
 if found{if binding==nil{return no,false};selected=sourceoption.Some(binding)}else{selected=sourceoption.None[*sourceValueTreeSeqBinding]()}
 if selected.IsEmpty(){return sourceoption.None[any](),true}
 return sourceoption.Some[any](selected.Get().value),true
}
func(m SourceValueTreeSeqMap)Apply(key SourceTreeSeqKey)(any,bool){
 value,k:=m.Get(key);if !k||value.IsEmpty(){return nil,false};return value.Get(),true
}
func(m SourceValueTreeSeqMap)Updated(key SourceTreeSeqKey,value any)(SourceValueTreeSeqMap,bool){
 var no SourceValueTreeSeqMap;ordering,mapping,ordinal,k:=m.fields();if !k||!key.valid()||value==nil{return no,false}
 binding,found,k:=mapping.Get(key);if !k{return no,false}
 var selected sourceoption.Option[*sourceValueTreeSeqBinding]
 if found{if binding==nil{return no,false};selected=sourceoption.Some(binding)}else{selected=sourceoption.None[*sourceValueTreeSeqBinding]()}
 // Original ordinal overflow reinsert branch on absent key held.
 if ordinal==-1&&selected.IsEmpty(){return no,false}
 if selected.IsDefined(){
  old:=selected.Get()
  ordering=ordering.include(old.ordinal,key) // first ctor arg before mapping update
  mapping,k=mapping.Updated(key,&sourceValueTreeSeqBinding{old.ordinal,value})
 }else{
  ordinal=increment(ordinal);ordering=ordering.append(ordinal,key)
  mapping,k=mapping.Updated(key,&sourceValueTreeSeqBinding{ordinal,value})
 }
 if !k{return no,false}
 owner:=&sourceValueTreeSeqOwner{ordering:ordering,mapping:mapping,ordinal:ordinal};owner.self=owner
 return SourceValueTreeSeqMap{positive:owner},true
}
