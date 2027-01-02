// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual GenericTriggerGenerator.scala reduceTree results.flatten and
// buildTriggersCovering Seq head/tail/filter: retained List or fitting
// lower source Vector receiver, not a native slice-to-source witness.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

type scopedSourceTriggerAppSeq struct{
    list *scopedSourceTriggerList[scopedSourceTriggerApplication]
    vector sourcewritervec.SourceWriterEffectVector[scopedSourceTriggerApplication]
    vectorMarked bool
}
func(s scopedSourceTriggerAppSeq)values()([]scopedSourceTriggerApplication,bool){
    if s.vectorMarked{
        if s.list!=nil||!s.vector.Known(){return nil,false}
        return s.vector.Values(),true
    }
    return sourceTriggerListValues(s.list),true
}
func(s scopedSourceTriggerAppSeq)isEmpty()(bool,bool){
    if s.vectorMarked{
        if s.list!=nil||!s.vector.Known(){return false,false}
        return s.vector.Len()==0,true
    }
    return s.list==nil,true
}
// Actual stable Nil pattern: List.equals shares the Nil reference for
// List or checks emptiness; for Vector Seq.sameElements compares
// Nil.knownSize=0 with Vector.knownSize before any iterator demand.
func(s scopedSourceTriggerAppSeq)nilPattern()(bool,bool){
    if s.vectorMarked{
        if s.list!=nil||!s.vector.Known(){return false,false}
        return s.vector.Len()==0,true
    }
    return s.list==nil,true
}
// Actual +: extractor independently tests isEmpty, then head, tail.
func(s scopedSourceTriggerAppSeq)headTail()(scopedSourceTriggerApplication,scopedSourceTriggerAppSeq,bool){
    if s.vectorMarked{
        if !s.vector.Known()||s.list!=nil||s.vector.Len()==0{return scopedSourceTriggerApplication{},scopedSourceTriggerAppSeq{},false}
        head:=s.vector.At(0)
        tail,known:=sourcewritervec.Tail(s.vector)
        if !known{return scopedSourceTriggerApplication{},scopedSourceTriggerAppSeq{},false}
        return head,scopedSourceTriggerAppSeq{vector:tail,vectorMarked:true},true
    }
    if s.list==nil{return scopedSourceTriggerApplication{},scopedSourceTriggerAppSeq{},false}
    return s.list.head,scopedSourceTriggerAppSeq{list:s.list.tail},true
}
func(s scopedSourceTriggerAppSeq)filter(p func(scopedSourceTriggerApplication)(bool,bool))(scopedSourceTriggerAppSeq,bool){
    if s.vectorMarked{
        if s.list!=nil||!s.vector.Known()||s.vector.Len()>32{return scopedSourceTriggerAppSeq{},false}
        var selected []scopedSourceTriggerApplication
        for i:=0;i<s.vector.Len();i++{
            value:=s.vector.At(i)
            match,known:=p(value);if !known{return scopedSourceTriggerAppSeq{},false}
            if match{selected=append(selected,value)}
        }
        if len(selected)==s.vector.Len(){return s,true}
        filtered,known:=sourcewritervec.BuildFrom(s.vector,selected)
        if !known{return scopedSourceTriggerAppSeq{},false}
        return scopedSourceTriggerAppSeq{vector:filtered,vectorMarked:true},true
    }
    list,known:=sourceTriggerListFilter(s.list,p)
    return scopedSourceTriggerAppSeq{list:list},known
}
func(s scopedSourceTriggerAppSeq)append(a scopedSourceTriggerApplication)(scopedSourceTriggerAppSeq,bool){
    if s.vectorMarked{
        if s.list!=nil||!s.vector.Known(){return scopedSourceTriggerAppSeq{},false}
        // Original ++ Seq(application): fresh singleton immutable List.
        suffix:=sourceTriggerListCons(a,nil)
        actual,known:=sourcewritervec.AppendIterableResult(s.vector,sourceTriggerListValues(suffix))
        if !known{return scopedSourceTriggerAppSeq{},false}
        return scopedSourceTriggerAppSeq{vector:actual,vectorMarked:true},true
    }
    return scopedSourceTriggerAppSeq{list:sourceTriggerListAppend(s.list,a)},true
}
type scopedSourceTriggerAppChildren struct{
    listProjection []scopedSourceTriggerAppSeq
    vector sourcewritervec.SourceWriterEffectVector[scopedSourceTriggerAppSeq]
    vectorMarked bool
}
func(c scopedSourceTriggerAppChildren)flatten()(scopedSourceTriggerAppSeq,bool){
    children:=c.listProjection
    if c.vectorMarked{
        if c.listProjection!=nil||!c.vector.Known(){return scopedSourceTriggerAppSeq{},false}
        children=c.vector.Values()
    }
    var vals []scopedSourceTriggerApplication
    for _,child:=range children{
        values,known:=child.values()
        if !known{return scopedSourceTriggerAppSeq{},false}
        vals=append(vals,values...)
    }
    if c.vectorMarked{
        result,known:=sourcewritervec.BuildFrom(c.vector,vals)
        if !known{return scopedSourceTriggerAppSeq{},false}
        return scopedSourceTriggerAppSeq{vector:result,vectorMarked:true},true
    }
    return scopedSourceTriggerAppSeq{list:sourceTriggerListFromBuilderValues(vals)},true
}
// Pure source class dispatch for actual getArgs family, no upstream
// eligibility callback or getArgs demand before original PF.
func scopedSourceTriggerVectorAppClass(exp Exp)bool{
    direct:=func(e Exp)bool{switch e.(type){case *FuncApp,*DomainFuncApp:return true;default:return false}}
    switch x:=exp.(type){
    case *Old:return direct(x.exp)
    case *LabelledOld:return direct(x.exp)
    default:return direct(exp)
    }
}
