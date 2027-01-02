// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// QuantifiedPermissions.scala186–190 actual attachMeta source info,
// DependencyAnalysisSourceInfo.scala24–34, Ast.scala348–357.
package silver

import "gobra-direct/viper/deps/sourceoption"

func scopedSourceQuantifiedDependencyInfoBound(x *ExpDependencyAnalysisSourceInfo)bool{
    if x==nil||x.Self()!=x||x.sourceQuantifiedInfoOwner!=x{return false}
    q,ok:=x.source.(*Forall)
    if !ok{return false}
    return sourceScopedQuantifiedDependencyOwner(q)&&x.pos!=nil
}
func scopedSourceQuantifierUniqueDependencyInfo(info Info,active map[*ConsInfo]bool)(sourceoption.Option[DependencyAnalysisSourceInfo],bool){
    no:=sourceoption.None[DependencyAnalysisSourceInfo]()
    if !sourceAnnotationInfoAdmitted(info){return no,false}
    // Actual ClassTag match before ConsInfo, selected dependency
    // source leaf instances only. The ordinary metadata path is not
    // a proof of a matching or missing retained source owner.
    if found,ok:=info.(DependencyAnalysisSourceInfo);ok{
        return sourceoption.Some[DependencyAnalysisSourceInfo](found),true
    }
    if c,ok:=info.(*ConsInfo);ok{
        if active[c]{return no,false}
        active[c]=true
        defer delete(active,c)
        head,known:=scopedSourceQuantifierUniqueDependencyInfo(c.head,active)
        if !known{return no,false}
        if head.IsDefined(){
            // Original Some(t) after matching the inner Some, not
            // returning the same head Option object.
            return sourceoption.Some[DependencyAnalysisSourceInfo](head.Get()),true
        }
        return scopedSourceQuantifierUniqueDependencyInfo(c.tail,active)
    }
    return no,true
}
func sourceScopedQuantifiedDependencyOwner(q *Forall)bool{
    if ScopedSourceLibraryQuantifierMarked(q){_,known:=sourceLibraryQuantifierFields(q);return known}
    _,known:=scopedSourceLowerQuantifierFields(q);return known
}
func scopedSourceQuantifiedCreateDependencyInfo(q *Forall)(DependencyAnalysisSourceInfo,bool){
    if !sourceScopedQuantifiedDependencyOwner(q){return nil,false}
    first,known:=scopedSourceQuantifierUniqueDependencyInfo(q.Info(),make(map[*ConsInfo]bool))
    if !known{return nil,false}
    if first.IsDefined(){
        // Original guard n.info.getUniqueInfo.nonEmpty, then a
        // separate n.info.getUniqueInfo.get, with fresh source Options.
        second,known:=scopedSourceQuantifierUniqueDependencyInfo(q.Info(),make(map[*ConsInfo]bool))
        if !known{return nil,false}
        return second.Get(),true
    }
    // Actual Forall is Exp, selected fresh source-info case class.
    created:=NewExpDependencyAnalysisSourceInfo(q,q.Pos())
    created.sourceQuantifiedInfoOwner=created
    return created,scopedSourceQuantifiedDependencyInfoBound(created)
}
func scopedSourceQuantifiedAttachMetaInfo(first *Forall,info Info)(Info,bool){
    source,known:=scopedSourceQuantifiedCreateDependencyInfo(first)
    if !known{return nil,false}
    // Actual attachMeta stable MakeInfoPair source then original info,
    // with source canonical Nil comment and false cache flag.
    if !sourceAnnotationInfoAdmitted(info){return nil,false}
    return sourceAnnotationMakePair(source,info),true
}
