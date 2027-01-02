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
//
// Modified 2027-01-01: selected Scala 2.13.18 Map.equals/getOrElse and
// immutable.ListMap.get/iterator. Notices retained under viper/port/licenses.
// Gobra Type.scala124 actual StructT clause ListMap equality only.
// No broader raw map or runtime/publication qualification.
package base

import (
    "unicode/utf8"
    ast "gobra-direct/ast/frontend"
    "gobra-direct/viper/rt"
)

// Exact source StructT first-list clauses owner. No derived lazy Map
// accessor is demanded merely to establish retained constructor identity.
func(t *StructT)ScopedSourceStructClauses()(StructClauseListMap,bool){
    if t==nil||t.sourceDerived==nil||t.sourceDerived.owner!=t||!t.clauses.sourceMarked{
        return StructClauseListMap{},false
    }
    return t.clauses,true
}
func sourceStructClauseValueKnown(c StructClauseT)bool{
    switch x:=c.(type){
    case *StructFieldT:return x!=nil&&x.structClauseValue!=nil
    case *StructEmbeddedT:return x!=nil&&x.structClauseValue!=nil
    default:return false
    }
}
func(m StructClauseListMap)sourceCaseGet(key string)ast.SourceAstOption[StructClauseT]{
    if !m.sourceMarked||!utf8.ValidString(key){panic(sourceStructClauseMapUnavailable{})}
    for node:=m.sourceRoot;node!=nil;node=node.next{
        // Original ListMap.Node.getInternal compares query key first.
        if key==node.key{
            if !sourceStructClauseValueKnown(node.value){panic(sourceStructClauseMapUnavailable{})}
            return ast.NewSourceAstSome[StructClauseT](node.value)
        }
    }
    return ast.NewSourceAstNone[StructClauseT]()
}
type sourceStructMapMissing struct{_ byte}
var sourceStructMapDefaultSentinel=&sourceStructMapMissing{}
func(m StructClauseListMap)sourceCaseGetOrElse(key string)any{
    found:=m.sourceCaseGet(key)
    if found.IsEmpty(){return sourceStructMapDefaultSentinel}
    return found.Get()
}

// Selected Map.equals: same actual ListMap root fast path; same size;
// this.forall(kv => other.getOrElse(kv._1, sentinel) == kv._2).
// ListMap.iterator's already retained insertion order projection is used.
// The value comparison order is right query result then left occurrence.
func(m StructClauseListMap)ScopedSourceCaseEquals(other StructClauseListMap,eq func(StructClauseT,StructClauseT)bool)(equal,known bool){
    if !m.sourceMarked||!other.sourceMarked||eq==nil{return false,false}
    if m.sourceRoot==other.sourceRoot{return true,true}
    left,lk:=m.ScopedSourceSize();right,rk:=other.ScopedSourceSize()
    if !lk||!rk{return false,false}
    if left!=right{return false,true}
    // Original Map.equals catches ClassCastException only in forall;
    // all technical refusal and other source failures propagate.
    defer func(){
        if failure:=recover();failure!=nil{
            if _,cast:=failure.(*rt.ClassCastException);cast{equal,known=false,true;return}
            panic(failure)
        }
    }()
    for _,entry:=range sourceStructClauseMapEntries(m.sourceRoot){
        if !sourceStructClauseValueKnown(entry.Clause){return false,false}
        value:=other.sourceCaseGetOrElse(entry.Name)
        if value==sourceStructMapDefaultSentinel{return false,true}
        rightValue,ok:=value.(StructClauseT)
        if !ok||!sourceStructClauseValueKnown(rightValue){return false,false}
        if !eq(rightValue,entry.Clause){return false,true}
    }
    return true,true
}
