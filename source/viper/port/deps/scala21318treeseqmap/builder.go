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

// Modified 2026-12-31: selected insertion-only single-use TreeSeqMap
// Builder translated to Go; post-result updated path remains unavailable.
// Scala 2.13.18 TreeSeqMap.scala SHA256
// 1e3d22e1915a9c9bfc51affb0c381b7ea8318186cb2b3c7b074297fa4ef70239.
// Exact LICENSE/NOTICE: ../../licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// SPDX-License-Identifier: Apache-2.0
package scala21318treeseqmap

import "gobra-direct/viper/deps/scalachamp"

// Actual source Builder used by StrictOptimizedMapOps.map. Mapping
// builder starts compact (MapBuilderImpl), unlike TreeSeqMap.empty's
// HashMap.empty. Ordering starts at Zero and ordinal 0 (not 1).
type configMapBuilder struct{
    owner *configMapBuilder
    bdr *scalachamp.MapBuilder[sourceString,*mappingBinding]
    ong *ordering
    ord int32
    aliased *ConfigTreeSeqMap
}
func newConfigMapBuilder()*configMapBuilder{
    bdr,known:=scalachamp.NewMapBuilder(mappingOps,scalachamp.SmallMapFactory)
    if !known{panic(OrderingUnavailable{"source TreeSeqMap Builder mapping"})}
    result:=&configMapBuilder{bdr:bdr,ong:emptyOrdering(),ord:0}
    result.owner=result
    return result
}

// Source addOne only prior to first result; after aliasing, the actual
// source calls updated, not yet admitted by this selected builder.
func(b *configMapBuilder) addOne(pair *ConfigPair){
    if b==nil||b.owner!=b||b.bdr==nil||b.ong==nil||!pair.valid(){panic(OrderingUnavailable{"source TreeSeqMap Builder addOne owner"})}
    if b.aliased!=nil{panic(OrderingUnavailable{"source TreeSeqMap Builder post-result updated"})}
    key,value:=pair.key,pair.value
    old,found,known:=b.bdr.GetBeforeResult(key)
    if !known{panic(OrderingUnavailable{"source TreeSeqMap Builder getOrElse"})}
    if found{
        if old==nil{panic(OrderingUnavailable{"source TreeSeqMap Builder mapping tuple"})}
        equal,known:=stringEqual(old.value,value)
        if !known{panic(OrderingUnavailable{"source TreeSeqMap Builder value equality"})}
        if !equal{
            if !b.bdr.Add(key,&mappingBinding{ordinal:old.ordinal,value:value}){panic(OrderingUnavailable{"source TreeSeqMap Builder addOne existing"})}
        }
    }else{
        if !b.bdr.Add(key,&mappingBinding{ordinal:b.ord,value:value}){panic(OrderingUnavailable{"source TreeSeqMap Builder addOne new"})}
        b.ong=b.ong.appendInPlace(b.ord,key)
        b.ord=increment(b.ord)
    }
}

func(b *configMapBuilder) result()*ConfigTreeSeqMap{
    if b==nil||b.owner!=b||b.bdr==nil||b.ong==nil{panic(OrderingUnavailable{"source TreeSeqMap Builder result owner"})}
    if b.aliased==nil{
        b.aliased=newConfigTreeSeqMap(b.ong,b.bdr.Result(),b.ord)
    }
    return b.aliased
}
