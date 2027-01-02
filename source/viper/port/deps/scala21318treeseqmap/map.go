/*
 * Scala (https://www.scala-lang.org)
 *
 * Copyright EPFL and Lightbend, Inc. dba Akka
 *
 * Licensed under Apache License 2.0
 * (http://www.apache.org/licenses/LICENSE-2.0).
 *
 * See the NOTICE file distributed with this work for
 * additional information regarding copyright ownership.
 */

// Modified 2026-12-31: selected concrete insertion-ordered String
// TreeSeqMap constructor, concat and iterator translated to Go.
// Scala 2.13.18 TreeSeqMap.scala SHA256
// 1e3d22e1915a9c9bfc51affb0c381b7ea8318186cb2b3c7b074297fa4ef70239.
// Exact LICENSE/NOTICE: ../../licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// SPDX-License-Identifier: Apache-2.0
package scala21318treeseqmap

import (
    "gobra-direct/viper/deps/scalachamp"
)

// Actual fresh source (ordinal,value) Tuple2 stored in HashMap.
type mappingBinding struct{
    ordinal int32
    value sourceString
}
var mappingOps=func()*scalachamp.MapOps[sourceString,*mappingBinding]{
    ops,known:=scalachamp.NewMapOps(sourceStringOps,func(a,b *mappingBinding)(bool,bool){
        if a==nil||b==nil{return false,false}
        return a==b,true
    })
    if !known{panic(OrderingUnavailable{"source TreeSeqMap mapping domain"})}
    return ops
}()

// Only the actual default OrderBy.Insertion and admitted String
// domain. This is not a generic source Map implementation.
type ConfigTreeSeqMap struct{
    owner *ConfigTreeSeqMap
    ordering *ordering
    mapping scalachamp.Map[sourceString,*mappingBinding]
    ordinal int32
}
func newConfigTreeSeqMap(ordering *ordering,mapping scalachamp.Map[sourceString,*mappingBinding],ordinal int32)*ConfigTreeSeqMap{
    if ordering==nil||!mapping.Valid(){panic(OrderingUnavailable{"source TreeSeqMap constructor"})}
    result:=&ConfigTreeSeqMap{ordering:ordering,mapping:mapping,ordinal:ordinal}
    result.owner=result
    return result
}
var emptyConfigMap=func()*ConfigTreeSeqMap{
    mapping,known:=scalachamp.EmptyMap(mappingOps,scalachamp.HashMapFactory)
    if !known{panic(OrderingUnavailable{"source TreeSeqMap empty HashMap"})}
    return newConfigTreeSeqMap(emptyOrdering(),mapping,0)
}()
func EmptyConfigMap()*ConfigTreeSeqMap{return emptyConfigMap}
func(m *ConfigTreeSeqMap) valid()bool{
    return m!=nil&&m.owner==m&&m.ordering!=nil&&m.mapping.Valid()
}
func increment(ord int32)int32{
    if ord==2147483647{return -2147483648}
    return ord+1
}

// Actual insertion-only TreeSeqMap.concat, source262-284. Initial
// increment even for empty suffix; duplicate equal value leaves the
// mapping and key occurrence untouched, duplicate unequal value creates
// a fresh mapping Tuple2 but does not replace the ordering key. New
// key updates HashMap before appending its ordering ordinal.
func(m *ConfigTreeSeqMap) ConcatPairs(suffix []*ConfigPair)*ConfigTreeSeqMap{
    return m.concat(func()(func()bool,func()*ConfigPair){
        index:=0
        return func()bool{return index<len(suffix)},func()*ConfigPair{
            pair:=suffix[index]
            index++
            return pair
        }
    })
}

// Source Map ++ Map obtains the suffix's actual iterator after
// incrementing the retained ordinal, not an eager tuple projection.
func(m *ConfigTreeSeqMap) ConcatMap(suffix *ConfigTreeSeqMap)*ConfigTreeSeqMap{
    return m.concat(func()(func()bool,func()*ConfigPair){
        iterator:=suffix.Iterator()
        return iterator.HasNext,iterator.Next
    })
}

func(m *ConfigTreeSeqMap) concat(iter func()(func()bool,func()*ConfigPair))*ConfigTreeSeqMap{
    if !m.valid(){panic(OrderingUnavailable{"source TreeSeqMap concat owner"})}
    ong,mng,ord:=m.ordering,m.mapping,increment(m.ordinal)
    hasNext,next:=iter()
    for hasNext(){
        pair:=next()
        if !pair.valid(){panic(OrderingUnavailable{"source TreeSeqMap concat Tuple2"})}
        k,v2:=pair.key,pair.value
        old,found,known:=mng.Get(k)
        if !known{panic(OrderingUnavailable{"source TreeSeqMap mapping.get"})}
        if found{
            if old==nil{panic(OrderingUnavailable{"source TreeSeqMap mapping Tuple2"})}
            equal,known:=stringEqual(old.value,v2)
            if !known{panic(OrderingUnavailable{"source TreeSeqMap mapping value equality"})}
            if !equal{
                mng,known=mng.Updated(k,&mappingBinding{ordinal:old.ordinal,value:v2})
                if !known{panic(OrderingUnavailable{"source TreeSeqMap mapping.updated"})}
            }
        }else{
            mng,known=mng.Updated(k,&mappingBinding{ordinal:ord,value:v2})
            if !known{panic(OrderingUnavailable{"source TreeSeqMap mapping.updated new key"})}
            ong=ong.append(ord,k)
            ord=increment(ord)
        }
    }
    // Source always allocates a fresh outer TreeSeqMap here, even for
    // no suffix entries, and retains the next ordinal rather than last.
    return newConfigTreeSeqMap(ong,mng,ord)
}

// Actual abstract iterator with retained mapping and ordering iterator.
// binding(k) = mapping(k).copy(_1 = k), fresh Tuple2 with the original
// order-key and current map value, not HashMap key enumeration order.
type ConfigIterator struct{
    owner *ConfigIterator
    mapping scalachamp.Map[sourceString,*mappingBinding]
    iter *orderingIterator
}
func(m *ConfigTreeSeqMap) Iterator()*ConfigIterator{
    if !m.valid(){panic(OrderingUnavailable{"source TreeSeqMap iterator owner"})}
    result:=&ConfigIterator{mapping:m.mapping,iter:m.ordering.iterator()}
    result.owner=result
    return result
}
func(i *ConfigIterator) HasNext()bool{
    if i==nil||i.owner!=i||i.iter==nil{panic(OrderingUnavailable{"source TreeSeqMap iterator"})}
    return i.iter.hasNext()
}
func(i *ConfigIterator) Next()*ConfigPair{
    if i==nil||i.owner!=i||i.iter==nil{panic(OrderingUnavailable{"source TreeSeqMap iterator"})}
    k:=i.iter.next()
    v,found,known:=i.mapping.Get(k)
    if !known{panic(OrderingUnavailable{"source TreeSeqMap binding lookup"})}
    if !found{panic(OrderingUnavailable{"source TreeSeqMap missing order key invariant"})}
    if v==nil||!v.value.valid(){panic(OrderingUnavailable{"source TreeSeqMap binding value"})}
    pair:=&ConfigPair{key:k,value:v.value}
    pair.owner=pair
    return pair
}
