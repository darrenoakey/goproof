// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Selected source comment laws, independently represented: Silver
// LoopDetector.scala24-27, Ast.scala426-429; Scala 2.13.18 immutable
// Seq.apply -> List.from, List.:::108-123 and appendedAll168-171.
// No broad List/Seq or JVM String identity representation.
package silver

import (
    "fmt"
    "reflect"
)

// Actual private immutable List nodes, only Nil and one fresh :: cell.
// The head is a text projection of the actual selected IdInfo comment;
// no String reference equality is exposed. Nonempty joins are held.
type sourceCommentList struct{
    owner *sourceCommentList
    head string
    tail *sourceCommentList
}
var sourceCommentNil=func()*sourceCommentList{
    n:=&sourceCommentList{}
    n.owner=n
    return n
}()
func newSourceSingletonComment(text string)*sourceCommentList{
    n:=&sourceCommentList{head:text,tail:sourceCommentNil}
    n.owner=n
    return n
}
func sourceCommentListValid(n *sourceCommentList)bool{
    return n!=nil&&n.owner==n&&(n==sourceCommentNil||n.tail==sourceCommentNil)
}
func sourceCommentListConcat(left,right *sourceCommentList)(*sourceCommentList,bool){
    if !sourceCommentListValid(left)||!sourceCommentListValid(right){return nil,false}
    // Actual List ::: checks the suffix first: empty suffix returns
    // original prefix; empty prefix returns original suffix.
    if right==sourceCommentNil{return left,true}
    if left==sourceCommentNil{return right,true}
    return nil,false
}

func sourceAnnotationCommentListOf(info Info)(*sourceCommentList,bool){
    switch x:=info.(type){
    case *NoInfoT:
        if x==NoInfo{return sourceCommentNil,true}
    case *AutoTriggeredT:
        if x==AutoTriggered{return sourceCommentNil,true}
    case *AnnotationInfo:
        if _,_,_,known:=x.sourceMap1Entry();known{return sourceCommentNil,true}
    case *ConsInfo:
        if x!=nil&&x.sourceAnnotationChainOwner==x&&sourceCommentListValid(x.sourceAnnotationComment){return x.sourceAnnotationComment,true}
    case *SourcePNodeInfo:
        if sourceParsedPNodeInfoKnown(x){return sourceCommentNil,true}
    case *StringDependencyAnalysisSourceInfo:
        if scopedSourceAssumeFalseHeadBound(x)||ScopedSourceSiliconStringDependencyInfoKnown(x){return sourceCommentNil,true}
    case *ExpDependencyAnalysisSourceInfo:
        if scopedSourceQuantifiedDependencyInfoBound(x)||sourceSiliconExpDependencyKnown(x){return sourceCommentNil,true}
    case *DependencyTypeInfo:
        if scopedSourceAssumeFalseTailBound(x){return sourceCommentNil,true}
    case *IdInfo:
        if x!=nil&&x.sourceOwner==x&&int64(x.id)>=-2147483648&&int64(x.id)<=2147483647{
            // Source def comment is recomputed every demand: Seq(s"id = $id").
            return newSourceSingletonComment(fmt.Sprintf("id = %d",x.id)),true
        }
    }
    return nil,false
}

// Source.Verifier.Info has an original Seq field, default Vector.empty.
// Existing bounded concrete class projection can establish emptiness
// only; this helper never returns or equates that sequence with Nil.
func sourceAnnotationReportingEmptyComment(info Info)bool{
    v:=reflect.ValueOf(info)
    if !v.IsValid()||v.Kind()!=reflect.Pointer||v.IsNil(){return false}
    t:=v.Type().Elem()
    return t.PkgPath()=="gobra-direct/reporting"&&t.Name()=="SourceVerifierInfo"&&len(info.Comment())==0
}
