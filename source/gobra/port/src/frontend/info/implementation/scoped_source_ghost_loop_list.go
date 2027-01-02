/*
 * Scala (https://www.scala-lang.org)
 *
 * Copyright EPFL and Lightbend, Inc. dba Akka
 *
 * Licensed under Apache License 2.0
 *
 * (http://www.apache.org/licenses/LICENSE-2.0).
 *
 * See the NOTICE file distributed with this work for
 * additional information regarding copyright ownership.
 */
//
// Modified 2027-01-01: selected Scala 2.13.18 immutable Seq/List.from,
// List.flatMap/map/exists and Option.iterator path from Gobra
// GhostWellDef.scala PForStmt. Notices retained under
// viper/port/licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// No general List/Option equality, publication or runtime claim.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
)

// The only list producers below are local source Seq(pre,post,Some(cond),
// Some(body)), its flatten, and its Boolean map. Private nil denotes the
// selected Nil; fresh Cons cells are linked forward before consumption.
type sourceGhostLoopCons[T any] struct{head T;tail *sourceGhostLoopCons[T]}
func sourceGhostLoopAppend[T any](head,tail **sourceGhostLoopCons[T],value T){
    next:=&sourceGhostLoopCons[T]{head:value}
    if *tail==nil{*head=next}else{(*tail).tail=next}
    *tail=next
}

// Only Option.iterator's selected empty/singleton cases. An empty
// iterator has no element demand; Some.get happens before fresh singleton.
type sourceGhostLoopIterator struct{value ast.PNode;remaining bool}
func sourceGhostLoopOptionIterator(opt ast.SourceAstOption[ast.PNode])*sourceGhostLoopIterator{
    if opt.IsEmpty(){return nil}
    return &sourceGhostLoopIterator{value:opt.Get(),remaining:true}
}

func(g scopedGhostRemaining)sourceGhostLoopChildFound(s *sourcebase.AttributeScope,x *ast.PForStmt)bool{
    pre,cond,post,body:=x.Pre,x.Cond,x.Post,x.Body
    // Original immutable Seq default factory is List; selected four
    // Option objects first, preserving covariance and fresh Somes.
    first:=ast.WidenSourceGhostLoopOption(pre)
    second:=ast.WidenSourceGhostLoopOption(post)
    third:=ast.NewSourceAstSome[ast.PNode](cond)
    fourth:=ast.NewSourceAstSome[ast.PNode](body)
    var options,end *sourceGhostLoopCons[ast.SourceAstOption[ast.PNode]]
    sourceGhostLoopAppend(&options,&end,first)
    sourceGhostLoopAppend(&options,&end,second)
    sourceGhostLoopAppend(&options,&end,third)
    sourceGhostLoopAppend(&options,&end,fourth)

    // Original List.flatten invokes flatMap of Option's iterator. Finish
    // its retained child List before any user classification callback.
    var nodes,nodeEnd *sourceGhostLoopCons[ast.PNode]
    for rest:=options;rest!=nil;rest=rest.tail{
        it:=sourceGhostLoopOptionIterator(rest.head)
        for it!=nil&&it.remaining{
            value:=it.value
            it.remaining=false
            sourceGhostLoopAppend(&nodes,&nodeEnd,value)
        }
    }
    // List.map is strict; exists may only inspect the completed booleans.
    var flags,flagEnd *sourceGhostLoopCons[bool]
    for rest:=nodes;rest!=nil;rest=rest.tail{
        sourceGhostLoopAppend(&flags,&flagEnd,g.local.nonGhost(s,rest.head))
    }
    for rest:=flags;rest!=nil;rest=rest.tail{
        if !rest.head{return true}
    }
    return false
}
