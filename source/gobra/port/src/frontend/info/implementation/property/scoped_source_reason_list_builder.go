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

// Modified 2027-01-01: selected strict immutable Iterable/List
// builder and subsequent Vector.from traversal for actual
// AdvancedMemberSet.flatMap(Vector[String]).toVector. The original
// Scala 2.13.18 licence and notices remain under
// viper/port/licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// No arbitrary List or native slice input/source ownership claim.
package property

import (
    "unicode/utf8"
    ast "gobra-direct/ast/frontend"
)

type ScopedSourceReasonVector struct{vector sourcePropertyReasonVector}
func ScopedSourceNoReasons()ScopedSourceReasonVector{
    return ScopedSourceReasonVector{vector:sourceEmptyReasons()}
}
func ScopedSourceOneReason(text string)ScopedSourceReasonVector{
    if !utf8.ValidString(text){panic(sourcePropertyResultUnavailable{})}
    return ScopedSourceReasonVector{vector:sourcePropertyReasonVector{identity:&sourcePropertyReasonCell{},values:[]string{text}}}
}
type sourceReasonCons struct{head string;next *sourceReasonCons}
type ScopedSourceReasonListBuilder struct{
    self *ScopedSourceReasonListBuilder
    head,tail *sourceReasonCons
    size int
    done bool
}
func NewScopedSourceReasonListBuilder()*ScopedSourceReasonListBuilder{
    b:=&ScopedSourceReasonListBuilder{}
    b.self=b
    return b
}
func(b *ScopedSourceReasonListBuilder)AddAll(v ScopedSourceReasonVector){
    if b==nil||b.self!=b||b.done{panic(sourcePropertyResultUnavailable{})}
    v.vector.check()
    for _,reason:=range v.vector.values{
        if int64(b.size)>=int64(1<<31-1){panic(sourcePropertyResultUnavailable{})}
        n:=&sourceReasonCons{head:reason}
        if b.head==nil{b.head=n}else{b.tail.next=n}
        b.tail=n
        b.size++
    }
}
func(b *ScopedSourceReasonListBuilder)ResultToVector()ScopedSourceReasonVector{
    if b==nil||b.self!=b||b.done{panic(sourcePropertyResultUnavailable{})}
    b.done=true
    // ListBuffer.result retains the completed source List. Only after
    // that strict result is complete, List.toVector reads the list.
    if b.head==nil{return ScopedSourceNoReasons()}
    var values []string
    for n:=b.head;n!=nil;n=n.next{values=append(values,n.head)}
    return ScopedSourceReasonVector{vector:sourcePropertyReasonVector{identity:&sourcePropertyReasonCell{},values:values}}
}
func ScopedSourceFailedPropFromReasons(v ScopedSourceReasonVector)ScopedSourcePropertyResult{
    v.vector.check()
    if len(v.vector.values)==0{return ScopedSourceSuccessProp()}
    // Original failedPropFromMessages retains the exact input Vector.
    return sourcePropertyResult(ast.NewSourceAstSome(v.vector))
}
