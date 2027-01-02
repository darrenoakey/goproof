// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// GenericTriggerGenerator.scala object TriggerSet and
// buildTriggersCovering (currentTrigger Nil, extraVars Seq.empty,
// List :+, ++ and distinct; actual result Tuple2).
// Scala 2.13.18 List.scala168–171,588–604 and MurmurHash3.listHash.
// Selected retained List/Tuple2 source law. Not a generic native slice
// identity inference, or active generator continuation.
package silver

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
)

// Nil is the canonical nil pointer in each typed List domain. All
// nonempty nodes are private immutable cons occurrences; tail reuse
// is retained so List.equals can short-circuit at any shared suffix.
type scopedSourceTriggerList[A any] struct{
    head A
    tail *scopedSourceTriggerList[A]
}
func sourceTriggerListCons[A any](head A,tail *scopedSourceTriggerList[A])*scopedSourceTriggerList[A]{
    return &scopedSourceTriggerList[A]{head,tail}
}

// Actual List.appendedAll(List) delegates to this ::: suffix: fresh
// copies of the prefix, retained right suffix. No native slice identity.
func sourceTriggerListConcat[A any](left,right *scopedSourceTriggerList[A])*scopedSourceTriggerList[A]{
    if left==nil{return right}
    if right==nil{return left}
    var prefix []A
    for n:=left;n!=nil;n=n.tail{prefix=append(prefix,n.head)}
    result:=right
    for i:=len(prefix)-1;i>=0;i--{result=sourceTriggerListCons(prefix[i],result)}
    return result
}
func sourceTriggerListAppend[A any](left *scopedSourceTriggerList[A],value A)*scopedSourceTriggerList[A]{
    return sourceTriggerListConcat(left,sourceTriggerListCons[A](value,nil))
}
func sourceTriggerListValues[A any](list *scopedSourceTriggerList[A])[]A{
    var values []A
    for n:=list;n!=nil;n=n.tail{values=append(values,n.head)}
    return values
}
func sourceTriggerListFromBuilderValues[A any](values []A)*scopedSourceTriggerList[A]{
    var result *scopedSourceTriggerList[A]
    for i:=len(values)-1;i>=0;i--{result=sourceTriggerListCons(values[i],result)}
    return result
}

// Actual List.equals: shared tail identity first, then emptiness,
// then left.head == right.head before stepping into the tails.
// No invented knownSize/length shortcut before actual prefix callbacks.
func sourceTriggerListEqual[A any](left,right *scopedSourceTriggerList[A],equal func(A,A)(bool,bool))(bool,bool){
    for{
        if left==right{return true,true}
        if left==nil||right==nil{return false,true}
        same,known:=equal(left.head,right.head)
        if !known||!same{return same,known}
        left,right=left.tail,right.tail
    }
}
func sourceTriggerListHash[A any](list *scopedSourceTriggerList[A],hash func(A)(uint32,bool))(uint32,bool){
    var fields []uint32
    for n:=list;n!=nil;n=n.tail{
        h,known:=hash(n.head)
        if !known{return 0,false}
        fields=append(fields,h)
    }
    return scalavalue.ScalaStrictSeqValueHash(fields),true
}

// Actual extraVars ++ extra followed by strict List.distinct.
// Its mutable.HashSet.add loop is the already retained source law;
// result is the fresh List builder output (canonical Nil if empty).
func sourceTriggerExtraVarsDistinct(left,right *scopedSourceTriggerList[*LocalVar],law *ScopedSourceTriggerLocalVarSeqLaw)(*scopedSourceTriggerList[*LocalVar],bool){
    if law==nil||law.ops==nil{return nil,false}
    combined:=sourceTriggerListConcat(left,right)
    values,known:=law.DistinctListValues(sourceTriggerListValues(combined))
    if !known{return nil,false}
    return sourceTriggerListFromBuilderValues(values),true
}

// One actual original TriggerSet constructor plus fresh source Tuple2
// owner. Future buildTriggersCovering source continuation must supply
// retained currentTrigger and extraVars List occurrences, not [] casts.
type scopedSourceTriggerCandidate struct{
    self *scopedSourceTriggerCandidate
    trigger *TriggerSet[Exp]
    terms *scopedSourceTriggerList[Exp]
    extra *scopedSourceTriggerList[*LocalVar]
}
func newScopedSourceTriggerCandidate(terms *scopedSourceTriggerList[Exp],extra *scopedSourceTriggerList[*LocalVar])*scopedSourceTriggerCandidate{
    p:=&scopedSourceTriggerCandidate{trigger:NewTriggerSet(sourceTriggerListValues(terms)),terms:terms,extra:extra}
    p.self=p
    return p
}
func(p *scopedSourceTriggerCandidate) bound()bool{
    if p==nil||p.self!=p||p.trigger==nil{return false}
    values:=p.trigger.Exps()
    i:=0
    for n:=p.terms;n!=nil;n=n.tail{
        if i>=len(values){return false}
        if _,known:=sourceTriggerExpressionKeyClass(n.head);!known{return false}
        if _,known:=sourceTriggerExpressionKeyClass(values[i]);!known||values[i]!=n.head{return false}
        i++
    }
    if i!=len(values){return false}
    for n:=p.extra;n!=nil;n=n.tail{
        if n.head==nil||n.head.Self()!=n.head{return false}
    }
    return true
}

// Actual Tuple2 equals first TriggerSet, then extraVars List.
// TriggerSet is a case class with one terms List field. Reference
// shortcuts retain actual owners and shared tails, not projected slices.
func sourceTriggerCandidateEqual(left,right *scopedSourceTriggerCandidate)(bool,bool){
    if !left.bound()||!right.bound(){return false,false}
    if left==right{return true,true}
    if left.trigger==right.trigger{
        if left.terms!=right.terms{return false,false}
    }else{
        same,known:=sourceTriggerListEqual(left.terms,right.terms,ScopedSourceTriggerExpressionEqual)
        if !known||!same{return same,known}
    }
    return sourceTriggerListEqual(left.extra,right.extra,SourceLocalVarEqual)
}
func sourceTriggerCandidateSame(left,right *scopedSourceTriggerCandidate)(bool,bool){
    if !left.bound()||!right.bound(){return false,false}
    return left==right,true
}
func sourceTriggerCandidateHash(p *scopedSourceTriggerCandidate)(uint32,bool){
    if !p.bound(){return 0,false}
    terms,known:=sourceTriggerListHash(p.terms,ScopedSourceTriggerExpressionHash)
    if !known{return 0,false}
    trigger,known:=scalavalue.ScalaCaseClassValueHash("TriggerSet",terms)
    if !known{return 0,false}
    extra,known:=sourceTriggerListHash(p.extra,SourceLocalVarHash)
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Tuple2",trigger,extra)
}

// Exact source List of filtered candidate Tuple2 occurrences distinct.
// No insertion-order host map or pointer-based product-key fallback.
func sourceTriggerCandidatesDistinct(candidates *scopedSourceTriggerList[*scopedSourceTriggerCandidate])(*scopedSourceTriggerList[*scopedSourceTriggerCandidate],bool){
    ops,known:=scalachamp.NewOps(sourceTriggerCandidateHash,sourceTriggerCandidateEqual,sourceTriggerCandidateSame)
    if !known{return nil,false}
    values,known:=scalachamp.SourceStrictListDistinct(sourceTriggerListValues(candidates),ops)
    if !known{return nil,false}
    return sourceTriggerListFromBuilderValues(values),true
}
