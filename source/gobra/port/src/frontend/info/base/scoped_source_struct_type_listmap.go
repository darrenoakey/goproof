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
// Modified 2027-01-01: selected ListMap String/Type builder and
// map/filter/concat source logic from Scala 2.13.18; original notices
// under viper/port/licenses, publication review required.
// Gobra Type.scala124–134 (Copyright (c) 2011-2020 ETH Zurich,
// MPL-2.0): actual three lazy derived StructT ListMaps.
package base
import(
    "reflect"
    "sync"
    "unicode/utf8"
    "gobra-direct/viper/rt"
)

type sourceStructTypeMapNode struct{key string;value Type;next *sourceStructTypeMapNode}
type ScopedSourceStructTypeListMap struct{root *sourceStructTypeMapNode;marked bool}
type sourceStructTypeMapBuilder struct{root *sourceStructTypeMapNode}
type sourceStructDerivedTypeMaps struct{
    owner *StructT
    mu sync.Mutex
    done [3]bool
    values [3]ScopedSourceStructTypeListMap
}
func sourceStructTypeEntryKnown(e StructTypeEntry)bool{
    v:=reflect.ValueOf(e.Typ)
    return utf8.ValidString(e.Name)&&v.IsValid()&&v.Kind()==reflect.Pointer&&!v.IsNil()
}
func(b *sourceStructTypeMapBuilder)addOne(e StructTypeEntry){
    if !sourceStructTypeEntryKnown(e){panic(sourceStructClauseMapUnavailable{})}
    for node:=b.root;node!=nil;node=node.next{
        if node.key==e.Name{node.value=e.Typ;return}
    }
    b.root=&sourceStructTypeMapNode{e.Name,e.Typ,b.root}
}
func(b *sourceStructTypeMapBuilder)addMap(m ScopedSourceStructTypeListMap){
    if !m.marked{panic(sourceStructClauseMapUnavailable{})}
    original:=b.root
    next:=original
    for _,e:=range m.Entries(){
        if !sourceStructTypeEntryKnown(e){panic(sourceStructClauseMapUnavailable{})}
        found:=false
        for node:=original;node!=nil;node=node.next{
            if node.key==e.Name{node.value=e.Typ;found=true;break}
        }
        if !found{next=&sourceStructTypeMapNode{e.Name,e.Typ,next}}
    }
    b.root=next
}
func(b *sourceStructTypeMapBuilder)result()ScopedSourceStructTypeListMap{
    return ScopedSourceStructTypeListMap{root:b.root,marked:true}
}
func(m ScopedSourceStructTypeListMap)Entries()[]StructTypeEntry{
    if !m.marked{panic(sourceStructClauseMapUnavailable{})}
    var reverse []StructTypeEntry
    for node:=m.root;node!=nil;node=node.next{reverse=append(reverse,StructTypeEntry{Name:node.key,Typ:node.value})}
    out:=make([]StructTypeEntry,len(reverse))
    for i,e:=range reverse{out[len(out)-1-i]=e}
    return out
}
func(m ScopedSourceStructTypeListMap)Size()int{
    if !m.marked{panic(sourceStructClauseMapUnavailable{})}
    n:=0
    for node:=m.root;node!=nil;node=node.next{n++}
    return n
}
func(m ScopedSourceStructTypeListMap)Contains(key string)bool{
    if !m.marked||!utf8.ValidString(key){panic(sourceStructClauseMapUnavailable{})}
    for node:=m.root;node!=nil;node=node.next{if key==node.key{return true}}
    return false
}
func(m ScopedSourceStructTypeListMap)Apply(key string)Type{
    if !m.marked||!utf8.ValidString(key){panic(sourceStructClauseMapUnavailable{})}
    for node:=m.root;node!=nil;node=node.next{if key==node.key{return node.value}}
    panic(rt.NewNoSuchElementException("key not found: "+key))
}
func(m ScopedSourceStructTypeListMap)Concat(other ScopedSourceStructTypeListMap)ScopedSourceStructTypeListMap{
    var b sourceStructTypeMapBuilder
    b.addMap(m)
    b.addMap(other)
    return b.result()
}
func(t *StructT)ScopedSourceDerivedMarked()bool{return t!=nil&&(t.sourceDerived!=nil||t.clauses.sourceMarked)}
func(t *StructT)sourceDerivedTypeMap(index int)ScopedSourceStructTypeListMap{
    if t==nil||t.sourceDerived==nil||t.sourceDerived.owner!=t||!t.clauses.sourceMarked||index<0||index>2{
        panic(sourceStructClauseMapUnavailable{})
    }
    d:=t.sourceDerived
    d.mu.Lock()
    defer d.mu.Unlock()
    if d.done[index]{return d.values[index]}
    clauses:=t.clauses
    if index!=0{
        // Actual filter/filterNot complete a fresh ListMap builder
        // before extractTyp map begins. Match only source concrete types.
        var filtered sourceStructClauseMapBuilder
        for _,entry:=range sourceStructClauseMapEntries(clauses.sourceRoot){
            _,field:=entry.Clause.(*StructFieldT)
            if (index==1&&field)||(index==2&&!field){filtered.addOne(entry)}
        }
        clauses=filtered.result()
    }
    var mapped sourceStructTypeMapBuilder
    for _,entry:=range sourceStructClauseMapEntries(clauses.sourceRoot){
        mapped.addOne(StructTypeEntry{Name:entry.Name,Typ:entry.Clause.Typ()})
    }
    result:=mapped.result()
    d.values[index]=result
    d.done[index]=true
    return result
}
func(t *StructT)ScopedSourceFieldsAndEmbedded()ScopedSourceStructTypeListMap{return t.sourceDerivedTypeMap(0)}
func(t *StructT)ScopedSourceFields()ScopedSourceStructTypeListMap{return t.sourceDerivedTypeMap(1)}
func(t *StructT)ScopedSourceEmbedded()ScopedSourceStructTypeListMap{return t.sourceDerivedTypeMap(2)}
