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

// SPDX-License-Identifier: Apache-2.0
// Selected Scala2.13.18 TreeSeqMap.scala4eaa8487 actual concat
// from a retained suffix TreeSeqMap, insertion ordering. Unlike
// ConcatPairs this obtains the suffix's actual Map iterator, not
// a List conversion. Erased covariance retains existing value owners.
package scala21318treeseqmap

import "gobra-direct/viper/deps/sourceoption"

func(m SourceValueTreeSeqMap) ConcatMap(suffix SourceValueTreeSeqMap,equal func(any,any)(bool,bool)) (SourceValueTreeSeqMap,bool) {
    var no SourceValueTreeSeqMap
    ong,mng,ord,known:=m.fields()
    if !known || equal==nil { return no,false }
    // Original increment before obtaining suffix.iterator, including
    // empty suffix, and fresh result even when no keys are read.
    ord=increment(ord)
    suffixOrdering,suffixMapping,_,known:=suffix.fields()
    if !known { return no,false }
    it:=suffixOrdering.iterator()
    for it.hasNext() {
        key:=it.next()
        stored,known:=suffixMapping.ApplyQualified(key)
        if !known || stored==nil || stored.value==nil { return no,false }
        // Original TreeSeqMap.binding(k) = mapping(k).copy(_1=k):
        // a fresh iterator Tuple2 retains original key/value owners.
        pair:=&SourceValueTreeSeqPair{key:key,value:stored.value}
        incomingKey,incomingValue:=pair.key,pair.value
        binding,found,known:=mng.Get(incomingKey)
        if !known { return no,false }
        selected:=sourceoption.None[*sourceValueTreeSeqBinding]()
        if found {
            if binding==nil { return no,false }
            selected=sourceoption.Some(binding)
        }
        if selected.IsDefined() {
            old:=selected.Get()
            same,known:=equal(old.value,incomingValue)
            if !known { return no,false }
            if !same {
                mng,known=mng.Updated(incomingKey,&sourceValueTreeSeqBinding{
                    ordinal:old.ordinal,value:incomingValue})
                if !known { return no,false }
            }
        } else {
            mng,known=mng.Updated(incomingKey,&sourceValueTreeSeqBinding{
                ordinal:ord,value:incomingValue})
            if !known { return no,false }
            ong=ong.append(ord,incomingKey)
            ord=increment(ord)
        }
    }
    result:=&sourceValueTreeSeqOwner{ordering:ong,mapping:mng,ordinal:ord}
    result.self=result
    return SourceValueTreeSeqMap{positive:result},true
}
