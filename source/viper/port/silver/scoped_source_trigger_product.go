// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expression.scala727 actual Trigger(exps) first-list only,
// generated retained List versus explicit retained lower Vector.
package silver

import (
    "reflect"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
)

type scopedSourceTriggerProductTerms struct{
    list *scopedSourceTriggerList[Exp]
    vector sourcewritervec.SourceWriterEffectVector[Exp]
    listMarked bool
    libraryMarked bool
    library sourcewriterlist.List[Exp]
}
func scopedSourceTriggerProductMarked(x *Trigger)bool{
    return sourceGeneratedTriggerMarked(x)||ScopedSourceExplicitTriggerMarked(x)||ScopedSourceLibraryTriggerMarked(x)
}
func scopedSourceTriggerProductFields(x *Trigger)(scopedSourceTriggerProductTerms,bool){
    if x==nil||x.Self()!=x{return scopedSourceTriggerProductTerms{},false}
    if ScopedSourceLibraryTriggerMarked(x){terms,known:=ScopedSourceLibraryTriggerTerms(x);return scopedSourceTriggerProductTerms{libraryMarked:true,library:terms},known}
    if sourceGeneratedTriggerMarked(x){
        terms,known:=sourceGeneratedTriggerTerms(x)
        return scopedSourceTriggerProductTerms{list:terms,listMarked:true},known
    }
    terms,known:=ScopedSourceExplicitTriggerTerms(x)
    return scopedSourceTriggerProductTerms{vector:terms},known
}
func scopedSourceTriggerProductTermsEqual(a,b scopedSourceTriggerProductTerms,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if equal==nil||a.listMarked!=b.listMarked||a.libraryMarked!=b.libraryMarked{return false,false}
    if a.libraryMarked{return sourcewriterlist.Equal(a.library,b.library,equal)}
    if a.listMarked{return sourceTriggerListEqual(a.list,b.list,equal)}
    return scopedSourceMethodCallVectorEqual(a.vector,b.vector,equal)
}
func ScopedSourceTriggerProductEqual(a,b *Trigger,equal func(Exp,Exp)(bool,bool))(bool,bool){
    av,ak:=scopedSourceTriggerProductFields(a)
    bv,bk:=scopedSourceTriggerProductFields(b)
    if !ak||!bk{return false,false}
    if a==b{return true,true}
    return scopedSourceTriggerProductTermsEqual(av,bv,equal)
}
func ScopedSourceTriggerProductHash(x *Trigger,hash func(Exp)(uint32,bool))(uint32,bool){
    fields,known:=scopedSourceTriggerProductFields(x)
    if !known||hash==nil{return 0,false}
    var h uint32
    if fields.libraryMarked{h,known=sourcewriterlist.Hash(fields.library,hash)}else if fields.listMarked{
        h,known=sourceTriggerListHash(fields.list,hash)
    }else{
        hashes:=make([]uint32,fields.vector.Len())
        for i:=0;i<fields.vector.Len();i++{
            hashes[i],known=hash(fields.vector.At(i))
            if !known{return 0,false}
        }
        h=scalavalue.ScalaStrictSeqValueHash(hashes)
    }
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Trigger",h)
}
func scopedSourceTriggerProductReadChildren(x *Trigger)(scopedSourceTriggerProductTerms,bool){
    fields,known:=scopedSourceTriggerProductFields(x)
    if !known{return scopedSourceTriggerProductTerms{},false}
    native:=x.Children()
    if len(native)!=1{return scopedSourceTriggerProductTerms{},false}
    terms,ok:=native[0].([]Exp)
    if !ok||len(terms)!=len(x.exps)||reflect.ValueOf(terms).Pointer()!=reflect.ValueOf(x.exps).Pointer(){return scopedSourceTriggerProductTerms{},false}
    return fields,true
}
func scopedSourceTriggerProductChildrenEqual(x *Trigger,mapped scopedSourceTriggerProductTerms,equal func(Exp,Exp)(bool,bool))(bool,bool){
    original,known:=scopedSourceTriggerProductReadChildren(x)
    if !known{return false,false}
    return scopedSourceTriggerProductTermsEqual(original,mapped,equal)
}
// Only the original WithMeta path carries unchanged first-list owner.
func scopedSourceTriggerProductWithMeta(x *Trigger,constructor func([]any)any,second []any)(*Trigger,bool){
    fields,known:=scopedSourceTriggerProductReadChildren(x)
    if !known||constructor==nil||len(second)!=3{return nil,false}
    for _,v:=range second{
        if v==nil{return nil,false}
        r:=reflect.ValueOf(v)
        if r.Kind()==reflect.Pointer&&r.IsNil(){return nil,false}
    }
    result,ok:=constructor(append([]any{x.exps},second...)).(*Trigger)
    if !ok||result==nil||result.Self()!=result{return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    if fields.libraryMarked{result.sourceLibraryTerms=&scopedSourceLibraryTriggerTerms{owner:result,terms:fields.library}}else if fields.listMarked{
        result.sourceGeneratedTerms=&scopedSourceGeneratedTriggerTerms{owner:result,terms:fields.list}
    }else{
        result.sourceExplicitTerms=&scopedSourceExplicitTriggerTerms{owner:result,terms:fields.vector}
    }
    _,known=scopedSourceTriggerProductFields(result)
    return result,known
}

func ScopedSourceTriggerProductStatus(t *Trigger)(marked,known bool){
    marked=scopedSourceTriggerProductMarked(t)
    if !marked{return false,false}
    _,known=scopedSourceTriggerProductFields(t)
    return marked,known
}

func ScopedSourceTriggerProductEach(t *Trigger,admit func(Exp)bool)bool{
    f,known:=scopedSourceTriggerProductFields(t);if !known||admit==nil{return false}
    if f.libraryMarked{return sourcewriterlist.Forall(f.library,admit)}
    if f.listMarked{
        for c:=f.list;c!=nil;c=c.tail{if !admit(c.head){return false}}
    }else{
        for i:=0;i<f.vector.Len();i++{if !admit(f.vector.At(i)){return false}}
    }
    return true
}
