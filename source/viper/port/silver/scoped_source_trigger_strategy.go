// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Actual Strategy.scala TopDown/Innermost unmatched recursive child map,
// distinct selected Trigger product List vs lower Vector.
package silver

import (
    "reflect"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
)
// Original List.map allocates each fresh cons immediately after the
// respective successful callback, linking the unpublished cells in
// source order. Nil keeps canonical empty.
func sourceTriggerListMap[A,B any](input *scopedSourceTriggerList[A],f func(A)(B,bool))(*scopedSourceTriggerList[B],bool){
    if f==nil{return nil,false}
    var head,tail *scopedSourceTriggerList[B]
    for cell:=input;cell!=nil;cell=cell.tail{
        value,known:=f(cell.head)
        if !known{return nil,false}
        next:=sourceTriggerListCons[B](value,nil)
        if head==nil{head=next}else{tail.tail=next}
        tail=next
    }
    return head,true
}
func scopedSourceTriggerProductMap(terms scopedSourceTriggerProductTerms,f func(Exp)(Exp,bool))(scopedSourceTriggerProductTerms,bool){
    var no scopedSourceTriggerProductTerms
    if f==nil{return no,false}
    if terms.libraryMarked{result,known:=sourcewriterlist.MapQualified(terms.library,f);if !known{return no,false};return scopedSourceTriggerProductTerms{libraryMarked:true,library:result},true}
    if terms.listMarked{
        result,known:=sourceTriggerListMap(terms.list,f)
        if !known{return no,false}
        return scopedSourceTriggerProductTerms{list:result,listMarked:true},true
    }
    result,known:=sourcewritervec.Map(terms.vector,f)
    if !known{return no,false}
    return scopedSourceTriggerProductTerms{vector:result},true
}
func scopedSourceTriggerProductRebuild(x *Trigger,mapped scopedSourceTriggerProductTerms)(*Trigger,bool){
    original,known:=scopedSourceTriggerProductFields(x)
    if !known||original.listMarked!=mapped.listMarked||original.libraryMarked!=mapped.libraryMarked{return nil,false}
    var values []Exp
    if mapped.libraryMarked{if !mapped.library.Known(){return nil,false};values=mapped.library.Values()}else if mapped.listMarked{values=sourceTriggerListValues(mapped.list)}else{
        if !sourcewritervec.SameCanonical(original.vector,mapped.vector){return nil,false}
        values=mapped.vector.Values()
    }
    constructor:=RewritableObj.primaryConstructors(x)
    first:=[]any{values}
    second:=x.GetMetadata()
    if len(second)!=3{return nil,false}
    for _,v:=range second{
        if v==nil{return nil,false}
        rv:=reflect.ValueOf(v)
        if rv.Kind()==reflect.Pointer&&rv.IsNil(){return nil,false}
    }
    result,ok:=constructor(append(first,second...)).(*Trigger)
    if !ok||result==nil||result.Self()!=result{return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    if mapped.libraryMarked{result.sourceLibraryTerms=&scopedSourceLibraryTriggerTerms{owner:result,terms:mapped.library}}else if mapped.listMarked{
        result.sourceGeneratedTerms=&scopedSourceGeneratedTriggerTerms{owner:result,terms:mapped.list}
    }else{
        result.sourceExplicitTerms=&scopedSourceExplicitTriggerTerms{owner:result,terms:mapped.vector}
    }
    _,known=scopedSourceTriggerProductFields(result)
    return result,known
}
// Actual selected unmatched source child operation. Caller is the
// original strategy and owns the recursive callback/ancestor context.
// This helper neither performs a root rule nor calls InitProperties.
func ScopedSourceRewriteTriggerChildren(x *Trigger,rewrite func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))(*Trigger,bool){
    fields,known:=scopedSourceTriggerProductReadChildren(x)
    if !known{return nil,false}
    mapped,known:=scopedSourceTriggerProductMap(fields,rewrite)
    if !known{return nil,false}
    same,known:=scopedSourceTriggerProductChildrenEqual(x,mapped,equal)
    if !known{return nil,false}
    if same{return x,true}
    return scopedSourceTriggerProductRebuild(x,mapped)
}
