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
// Modified 2027-01-01: selected Go translation of Scala 2.13.18
// immutable/ListMap.scala and StrictOptimizedMapOps/IterableOps.
// Original license and notice retained under viper/port/licenses;
// future distribution review required. Actual Gobra TypeTyping.scala
// struct clause String/StructClauseT map family only.
package base

import "unicode/utf8"

// Actual immutable ListMap reversed insertion chain. Nil represents
// canonical EmptyListMap; marked carrier distinguishes source from
// ordinary projection. Nodes after publication are immutable.
type sourceStructClauseMapNode struct{
    key string
    value StructClauseT
    next *sourceStructClauseMapNode
}
type sourceStructClauseMapUnavailable struct{}
func(sourceStructClauseMapUnavailable)Error()string{return "actual source struct clause ListMap unavailable"}
func sourceStructClauseEntryAdmitted(e StructClauseEntry)bool{
    if !utf8.ValidString(e.Name){return false}
    switch c:=e.Clause.(type){
    case *StructFieldT:return c!=nil
    case *StructEmbeddedT:return c!=nil
    default:return false
    }
}
func NewScopedSourceEmptyStructClauseListMap()StructClauseListMap{return StructClauseListMap{sourceMarked:true}}

// Actual Node.updated: scan newest to oldest, query key first.
// Reuse identical value occurrence; otherwise copy only prefix and
// original matching key with new value, retaining untouched tail.
func(m StructClauseListMap) ScopedSourceUpdated(e StructClauseEntry)StructClauseListMap{
    if !m.sourceMarked||!sourceStructClauseEntryAdmitted(e){panic(sourceStructClauseMapUnavailable{})}
    var prefix []*sourceStructClauseMapNode
    for cur:=m.sourceRoot;cur!=nil;cur=cur.next{
        if e.Name==cur.key{
            if e.Clause==cur.value{return m}
            next:=&sourceStructClauseMapNode{cur.key,e.Clause,cur.next}
            for i:=len(prefix)-1;i>=0;i--{
                head:=prefix[i]
                next=&sourceStructClauseMapNode{head.key,head.value,next}
            }
            return StructClauseListMap{sourceRoot:next,sourceMarked:true}
        }
        prefix=append(prefix,cur)
    }
    return StructClauseListMap{sourceRoot:&sourceStructClauseMapNode{e.Name,e.Clause,m.sourceRoot},sourceMarked:true}
}

// Actual iterator walks newest-first internal nodes and prepends to
// results, returning first-insertion order. Never infer from Go map.
// Native result slice is only the immediate ordered iteration.
func sourceStructClauseMapEntries(root *sourceStructClauseMapNode)[]StructClauseEntry{
    var reversed []StructClauseEntry
    for n:=root;n!=nil;n=n.next{reversed=append(reversed,StructClauseEntry{n.key,n.value})}
    entries:=make([]StructClauseEntry,len(reversed))
    for i,e:=range reversed{entries[len(reversed)-1-i]=e}
    return entries
}

// Fresh unaliased builder only (actual ListMap.apply of singleton,
// or strictOptimizedConcat). It owns copied nodes, never mutates any
// published input map. Original result makes builder aliased; this
// selected one-result operation does not expose/reuse the builder.
type sourceStructClauseMapBuilder struct{root *sourceStructClauseMapNode}
func sourceStructClauseBuilderReplace(root *sourceStructClauseMapNode,e StructClauseEntry)bool{
    for n:=root;n!=nil;n=n.next{
        // Original unaliased builder compares stored key first.
        if n.key==e.Name{n.value=e.Clause;return true}
    }
    return false
}
func(b *sourceStructClauseMapBuilder) addOne(e StructClauseEntry){
    if !sourceStructClauseEntryAdmitted(e){panic(sourceStructClauseMapUnavailable{})}
    if !sourceStructClauseBuilderReplace(b.root,e){b.root=&sourceStructClauseMapNode{e.Name,e.Clause,b.root}}
}
func(b *sourceStructClauseMapBuilder) addMap(m StructClauseListMap){
    if !m.sourceMarked{panic(sourceStructClauseMapUnavailable{})}
    old:=b.root
    next:=old
    // Actual builder addAll(map): if already nonempty search only
    // the old underlying chain, since suffix map keys are unique;
    // otherwise copy all original iterator entries into new nodes.
    for _,entry:=range sourceStructClauseMapEntries(m.sourceRoot){
        if old==nil||!sourceStructClauseBuilderReplace(old,entry){
            next=&sourceStructClauseMapNode{entry.Name,entry.Clause,next}
        }
    }
    b.root=next
}
func(b *sourceStructClauseMapBuilder) result()StructClauseListMap{
    return StructClauseListMap{sourceRoot:b.root,sourceMarked:true}
}
func NewScopedSourceSingleStructClauseListMap(e StructClauseEntry)StructClauseListMap{
    var b sourceStructClauseMapBuilder
    b.addOne(e)
    return b.result()
}
func(m StructClauseListMap) ScopedSourceConcat(other StructClauseListMap)StructClauseListMap{
    var b sourceStructClauseMapBuilder
    b.addMap(m)
    b.addMap(other)
    return b.result()
}

// Actual ListMap.size counts newest-first chain without constructing
// iterator tuples. Used before the original guarded zip in type identity.
func(m StructClauseListMap) ScopedSourceMarked()bool{return m.sourceMarked}
func(m StructClauseListMap) ScopedSourceSize()(int,bool){
    if !m.sourceMarked{return 0,false}
    count:=0
    for n:=m.sourceRoot;n!=nil;n=n.next{count++}
    return count,true
}
