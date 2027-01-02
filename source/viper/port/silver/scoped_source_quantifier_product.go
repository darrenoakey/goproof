// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expression.scala Forall/Exists actual first-list variables,
// triggers, exp; generated source List versus original lower Vector.
package silver

import (
    "reflect"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewritervec"
)

type scopedSourceQuantifierProductFields struct{
    variables ScopedSourceQuantifierDeclVector
    triggers ScopedSourceQuantifierTriggerVector
    list *scopedSourceTriggerList[*Trigger]
    listMarked bool
    body Exp
}
func sourceQuantifiedProductFields(q QuantifiedExp)(scopedSourceQuantifierProductFields,bool){
    var no scopedSourceQuantifierProductFields
    fields,known:=scopedSourceLowerQuantifierFields(q)
    if !known{return no,false}
    body:=q.Exp()
    if !sourceTriggerPrefixBodyOwner(body){return no,false}
    return scopedSourceQuantifierProductFields{variables:fields.variables,triggers:fields.vector,list:fields.triggers,listMarked:fields.listMarked,body:body},true
}
func sourceQuantifiedProductTag(q QuantifiedExp)(string,bool){
    switch q.(type){case *Forall:return "Forall",true;case *Exists:return "Exists",true}
    return "",false
}
func sourceQuantifiedVectorHash[A Node](v sourcewritervec.SourceWriterEffectVector[A],hash func(Node)(uint32,bool))(uint32,bool){
    if !v.Known()||hash==nil{return 0,false}
    hashes:=make([]uint32,v.Len())
    for i:=0;i<v.Len();i++{
        h,known:=hash(v.At(i))
        if !known{return 0,false}
        hashes[i]=h
    }
    return scalavalue.ScalaStrictSeqValueHash(hashes),true
}
func ScopedSourceQuantifiedProductHash(q QuantifiedExp,hash func(Node)(uint32,bool))(uint32,bool){
    if ScopedSourceLibraryQuantifierMarked(q){return sourceLibraryQuantifierHash(q,hash)}
    fields,known:=sourceQuantifiedProductFields(q)
    if !known||hash==nil{return 0,false}
    tag,known:=sourceQuantifiedProductTag(q)
    if !known{return 0,false}
    variables,known:=sourceQuantifiedVectorHash(fields.variables.lower,hash)
    if !known{return 0,false}
    var triggers uint32
    if fields.listMarked{
        triggers,known=sourceTriggerListHash(fields.list,func(t *Trigger)(uint32,bool){return hash(t)})
    }else{
        triggers,known=sourceQuantifiedVectorHash(fields.triggers.lower,hash)
    }
    if !known{return 0,false}
    body,known:=hash(fields.body)
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash(tag,variables,triggers,body)
}
func sourceQuantifiedProductTriggerEqual(a,b scopedSourceQuantifierProductFields,equal func(Node,Node)(bool,bool))(bool,bool){
    if a.listMarked!=b.listMarked{return false,false}
    cmp:=func(x,y *Trigger)(bool,bool){return equal(x,y)}
    if a.listMarked{return sourceTriggerListEqual(a.list,b.list,cmp)}
    return scopedSourceMethodCallVectorEqual(a.triggers.lower,b.triggers.lower,cmp)
}
func sourceQuantifiedFieldsEqual(a,b scopedSourceQuantifierProductFields,equal func(Node,Node)(bool,bool))(bool,bool){
    if equal==nil{return false,false}
    same,known:=scopedSourceMethodCallVectorEqual(a.variables.lower,b.variables.lower,func(x,y *LocalVarDecl)(bool,bool){return equal(x,y)})
    if !known||!same{return same,known}
    same,known=sourceQuantifiedProductTriggerEqual(a,b,equal)
    if !known||!same{return same,known}
    return equal(a.body,b.body)
}
func ScopedSourceQuantifiedProductEqual(a,b QuantifiedExp,equal func(Node,Node)(bool,bool))(bool,bool){
    if ScopedSourceLibraryQuantifierMarked(a)||ScopedSourceLibraryQuantifierMarked(b){return sourceLibraryQuantifierEqual(a,b,equal)}
    af,ak:=sourceQuantifiedProductFields(a)
    bf,bk:=sourceQuantifiedProductFields(b)
    if !ak||!bk{return false,false}
    if a==b{return true,true}
    at,ak:=sourceQuantifiedProductTag(a)
    bt,bk:=sourceQuantifiedProductTag(b)
    if !ak||!bk{return false,false}
    if at!=bt{return false,true}
    return sourceQuantifiedFieldsEqual(af,bf,equal)
}
func sourceQuantifiedProductVariableSlot(q QuantifiedExp,slot any)bool{
    native,ok:=slot.([]*LocalVarDecl)
    current:=q.Variables()
    return ok&&len(native)==len(current)&&reflect.ValueOf(native).Pointer()==reflect.ValueOf(current).Pointer()
}
func sourceQuantifiedProductTriggerSlot(q QuantifiedExp,slot any)bool{
    native,ok:=slot.([]*Trigger)
    current:=q.(interface{Triggers()[]*Trigger}).Triggers()
    return ok&&len(native)==len(current)&&reflect.ValueOf(native).Pointer()==reflect.ValueOf(current).Pointer()
}
func sourceQuantifiedProductReadChildren(q QuantifiedExp)(scopedSourceQuantifierProductFields,bool){
    fields,known:=sourceQuantifiedProductFields(q)
    if !known{return scopedSourceQuantifierProductFields{},false}
    slots:=q.Children()
    if len(slots)!=3||!sourceQuantifiedProductVariableSlot(q,slots[0])||!sourceQuantifiedProductTriggerSlot(q,slots[1]){return scopedSourceQuantifierProductFields{},false}
    body,ok:=slots[2].(Exp)
    if !ok||!sourceTriggerPrefixBodyOwner(body)||body!=fields.body{return scopedSourceQuantifierProductFields{},false}
    return fields,true
}
func sourceQuantifiedProductChildrenEqual(q QuantifiedExp,mapped scopedSourceQuantifierProductFields,equal func(Node,Node)(bool,bool))(bool,bool){
    original,known:=sourceQuantifiedProductFields(q)
    if !known||equal==nil{return false,false}
    // Actual repeated lazy Children read, short-circuit each slot in
    // product order, not a second full map.
    children:=q.Children()
    if len(children)!=3||!sourceQuantifiedProductVariableSlot(q,children[0]){return false,false}
    same,known:=scopedSourceMethodCallVectorEqual(original.variables.lower,mapped.variables.lower,func(x,y *LocalVarDecl)(bool,bool){return equal(x,y)})
    if !known||!same{return same,known}
    if !sourceQuantifiedProductTriggerSlot(q,children[1]){return false,false}
    same,known=sourceQuantifiedProductTriggerEqual(original,mapped,equal)
    if !known||!same{return same,known}
    body,ok:=children[2].(Exp)
    if !ok||!sourceTriggerPrefixBodyOwner(body)||body!=original.body{return false,false}
    return equal(body,mapped.body)
}

// Source marker presence is distinct from valid retained lower product.
// Public selected consumers must refuse invalid marked before identity.
func ScopedSourceQuantifiedProductStatus(q QuantifiedExp)(marked,known bool){
    marked=scopedSourceLowerQuantifierMarked(q)
    if !marked{return false,false}
    if ScopedSourceLibraryQuantifierMarked(q){_,known=sourceLibraryQuantifierFields(q);return marked,known}
    _,known=sourceQuantifiedProductFields(q)
    return marked,known
}

// Selected pure admission callback, not lazy Children or generic
// visitor. Demand all concrete constructor fields in original order.
func ScopedSourceQuantifiedProductEach(q QuantifiedExp,admit func(Node)bool)bool{
    if ScopedSourceLibraryQuantifierMarked(q){
        f,known:=sourceLibraryQuantifierFields(q);if !known||admit==nil{return false}
        return sourceLibrarySeqForall(f.vars,func(d *LocalVarDecl)bool{return admit(d)})&&sourceLibrarySeqForall(f.triggers,func(t *Trigger)bool{return admit(t)})&&admit(f.body)
    }
    f,known:=sourceQuantifiedProductFields(q);if !known||admit==nil{return false}
    for i:=0;i<f.variables.lower.Len();i++{if !admit(f.variables.lower.At(i)){return false}}
    if f.listMarked{
        for c:=f.list;c!=nil;c=c.tail{if !admit(c.head){return false}}
    }else{
        for i:=0;i<f.triggers.lower.Len();i++{if !admit(f.triggers.lower.At(i)){return false}}
    }
    return admit(f.body)
}
