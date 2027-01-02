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

// Modified 2026-12-31: selected prefix of StrictOptimizedMapOps.map
// and strictOptimizedMap, preserving actual builder/iterator ownership.
// No fabricated callback result or arbitrary callback entry.
// Scala 2.13.18 StrictOptimizedMapOps.scala27-28
// and StrictOptimizedIterableOps.scala97-103.
// Exact LICENSE/NOTICE: ../../licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// SPDX-License-Identifier: Apache-2.0
package scala21318treeseqmap

// Private continuation of the actual strict map loop. A callback
// input remains pending until a real source callback result can be
// represented. No method to invent that result is provided here.
type ConfigMapPrefix struct{
    owner *ConfigMapPrefix
    builder *configMapBuilder
    iterator *ConfigIterator
    pending *ConfigPair
    exhausted bool
}
func(m *ConfigTreeSeqMap) BeginStrictMapPrefix()*ConfigMapPrefix{
    // Source strictOptimizedMap(mapFactory.newBuilder,f) creates
    // builder before entering method and demanding iterator.
    b:=newConfigMapBuilder()
    i:=m.Iterator()
    result:=&ConfigMapPrefix{builder:b,iterator:i}
    result.owner=result
    return result
}
func(p *ConfigMapPrefix) valid()bool{
    return p!=nil&&p.owner==p&&p.builder!=nil&&p.iterator!=nil
}
func(p *ConfigMapPrefix) NextCallbackInput()(*ConfigPair,bool){
    if !p.valid()||p.pending!=nil||p.exhausted{panic(OrderingUnavailable{"source TreeSeqMap strict map callback owner"})}
    if !p.iterator.HasNext(){
        p.exhausted=true
        return nil,false
    }
    input:=p.iterator.Next()
    p.pending=input
    return input,true
}
func(p *ConfigMapPrefix) ResultAfterExhaustion()*ConfigTreeSeqMap{
    if !p.valid()||p.pending!=nil||!p.exhausted{panic(OrderingUnavailable{"source TreeSeqMap strict map incomplete callback"})}
    return p.builder.result()
}
