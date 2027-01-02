/*
 * Scala (https://www.scala-lang.org)
 * Copyright EPFL and Lightbend, Inc. dba Akka
 * Licensed under Apache License 2.0
 * (http://www.apache.org/licenses/LICENSE-2.0).
 * See the NOTICE file distributed with this work for
 * additional information regarding copyright ownership.
 */
// Modified 2027-01-01: selected actual immutable Iterable collect
// List builder, followed by Vector.from, for Gobra AdvancedMemberSet.
// Original caller logic: Copyright (c) 2011-2020 ETH Zurich,
// Gobra AdvancedMemberSet.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Original Scala 2.13.18 licenses and notices remain in
// viper/port/licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// No arbitrary native slice ownership or general Map/Vector backing parity.
package resolution

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
)
type sourceMemberCollectCons[A any]struct{head A;tail *sourceMemberCollectCons[A]}
type sourceMemberCollectCell[A any]struct{values []A}
type SourceMemberCollectVector[A any]struct{
    identity any
    cell *sourceMemberCollectCell[A]
}
func(v SourceMemberCollectVector[A])known()bool{
    if v.cell==nil{return v.identity==ast.SourceCanonicalVector0Reference()}
    return v.identity==v.cell&&len(v.cell.values)>0
}
func(v SourceMemberCollectVector[A])Forall(f func(A)bool)(bool,bool){
    if !v.known()||f==nil{return false,false}
    if v.cell==nil{return true,true}
    for _,x:=range v.cell.values{if !f(x){return false,true}}
    return true,true
}
func(v SourceMemberCollectVector[A])Each(f func(A)bool)(bool,bool){
    return v.Forall(f)
}
// Source collect's outer applyOrElse evaluates the actual user PF guard
// first; only a match invokes f(n,m). Result type A is the generic
// iterable collect (not the Map-returning tuple-specialized overload).
// The complete List builder result precedes Vector.from and any later callback.
func PrepareSourceMemberCollect[M st.TypeMember,A any](s *PreparedAdvancedMemberSet[M],defined func(string,M)bool,apply func(string,M)A)(SourceMemberCollectVector[A],bool){
    var zero SourceMemberCollectVector[A]
    if s==nil||!s.UsesMemberNameDomain(s.domain)||defined==nil||apply==nil{return zero,false}
    var head,tail *sourceMemberCollectCons[A]
    size:=0
    if !s.internal.Each(func(e scalachamp.MapEntry[MemberNameReference,*Record[M]])bool{
        n,ok:=e.Key.Text()
        r:=e.Value
        if !ok||r==nil||!r.sourceRecordKnown(){return false}
        if !defined(n,r.Member){return true}
        value:=apply(n,r.Member)
        if int64(size)>=2147483647{return false}
        next:=&sourceMemberCollectCons[A]{head:value}
        if head==nil{head=next}else{tail.tail=next}
        tail=next
        size++
        return true
    }){return zero,false}
    if head==nil{return SourceMemberCollectVector[A]{identity:ast.SourceCanonicalVector0Reference()},true}
    values:=make([]A,0,size)
    for p:=head;p!=nil;p=p.tail{values=append(values,p.head)}
    cell:=&sourceMemberCollectCell[A]{values:values}
    return SourceMemberCollectVector[A]{identity:cell,cell:cell},true
}
