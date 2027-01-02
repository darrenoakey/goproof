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
// Selected positive TreeSeqMap literal actual MapFactory.apply,
// TreeSeqMap.from/Builder in Scala2.13.18 Factory.scala4a05e6ce,
// TreeSeqMap.scala4eaa8487. Retain actual erased generic value owners,
// not native maps or reconstructed String/boxed primitive identities.
package scala21318treeseqmap

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// Original Map receiver first, then actual non-TreeSeqMap varargs
// sequence with retained Tuple2 fields. Its ++= traverses that source
// iterator once into the actual compact builder, starting ordinal 0.
// Empty literal is the separate actual source NewSourceValueTreeSeqEmptyLiteral.
func NewSourceValueTreeSeqLiteral(module func()bool,varargs func()(sourcewriterlist.List[*SourceValueTreeSeqPair],bool),equal func(any,any)(bool,bool)) (SourceValueTreeSeqMap,bool) {
    var no SourceValueTreeSeqMap
    if module==nil || varargs==nil || equal==nil || !module() { return no,false }
    pairs,known:=varargs()
    if !known || !pairs.Known() || pairs.IsEmpty() { return no,false }
    b,known:=scalachamp.NewMapBuilder(sourceValueTreeSeqOps,scalachamp.SmallMapFactory)
    if !known { return no,false }
    ong:=emptyOrdering()
    ord:=int32(0)
    it,known:=sourcewriterlist.NewSourceListIterator(pairs)
    if !known { return no,false }
    for {
        more,known:=it.HasNext()
        if !known { return no,false }
        if !more { break }
        p,known:=it.Next()
        if !known || p==nil || !p.key.valid() || p.value==nil { return no,false }
        old,found,known:=b.GetBeforeResult(p.key)
        if !known { return no,false }
        if found {
            if old==nil { return no,false }
            // Original insertion-order Builder replacement only when
            // old and incoming actual retained values differ.
            same,known:=equal(old.value,p.value)
            if !known { return no,false }
            if !same {
                if !b.Add(p.key,&sourceValueTreeSeqBinding{ordinal:old.ordinal,value:p.value}) {
                    return no,false
                }
            }
        } else {
            if !b.Add(p.key,&sourceValueTreeSeqBinding{ordinal:ord,value:p.value}) {
                return no,false
            }
            ong=ong.appendInPlace(ord,p.key)
            ord=increment(ord)
        }
    }
    mapping:=b.Result()
    if !mapping.Valid() || mapping.Len()==0 { return no,false }
    result:=&sourceValueTreeSeqOwner{ordering:ong,mapping:mapping,ordinal:ord}
    result.self=result
    return SourceValueTreeSeqMap{positive:result},true
}
