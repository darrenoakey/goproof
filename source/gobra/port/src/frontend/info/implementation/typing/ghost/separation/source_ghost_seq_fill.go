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
// Modified 2027-01-01: selected Go translation of Scala 2.13.18
// immutable Seq.fill, List.from/prependedAll and Vector.from actual
// constant-true path. Original license and notices are retained under
// viper/port/licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// This selected source operation admits no arbitrary List/Vector input.
package separation

type sourceGhostFillCons struct{
    head bool
    next *sourceGhostFillCons
}

// Original immutable SeqFactory.Delegate[Seq](List) fill uses
// View.Fill knownSize=n.max(0), then List.from = Nil.prependedAll;
// positive result links fresh Cons in forward iterator order before
// returning. Private nil is the selected empty-list reference.
// Actual List.toVector then uses Vector.from: Nil knownSize=0,
// positive List unknown size, strict Vector builder traversal. The
// intermediate list is fully constructed before output traversal.
func ScopedSourceGhostSeqFillToVector(arity int)GhostType{
    if arity<=0{return newSourceGhostTuple(newSourceGhostVector(nil))}
    if int64(arity)>int64(1<<31-1){panic(sourceGhostVectorUnavailable{})}
    var list,tail *sourceGhostFillCons
    for i:=0;i<arity;i++{
        node:=&sourceGhostFillCons{head:true}
        if list==nil{list=node}else{tail.next=node}
        tail=node
    }
    var values []bool
    for current:=list;current!=nil;current=current.next{
        values=append(values,current.head)
    }
    return newSourceGhostTuple(newSourceGhostVector(values))
}
