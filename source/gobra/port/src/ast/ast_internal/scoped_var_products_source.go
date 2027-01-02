// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:1290–1347. The six sealed Var products,
// for actual method/constant source product laws. Dormant source only.
package internal

import (
    "unicode/utf8"

    "gobra-direct/util"
)

// Only the first product list participates in case-class equality/hash.
// GlobalVar.name is the complete GlobalVarProxy product, not its derived id;
// the second-list Info and all marker embeddings are excluded.
type scopedSourceVarValue struct {
    tag string
    id string
    name *GlobalVarProxy
    typ Type
}

func scopedSourceVarProduct(v Var)(scopedSourceVarValue,bool){
    switch x:=v.(type){
    case *ParameterIn:
        if x!=nil{return scopedSourceVarValue{tag:"In",id:x.Id,typ:x.Typ_},true}
    case *ParameterOut:
        if x!=nil{return scopedSourceVarValue{tag:"Out",id:x.Id,typ:x.Typ_},true}
    case *BoundVar:
        if x!=nil{return scopedSourceVarValue{tag:"BoundVar",id:x.Id,typ:x.Typ},true}
    case *LocalVar:
        if x!=nil{return scopedSourceVarValue{tag:"LocalVar",id:x.Id,typ:x.Typ},true}
    case *GlobalVar:
        if x!=nil{return scopedSourceVarValue{tag:"GlobalVar",name:x.Name,typ:x.Typ},true}
    case *GlobalConstVal:
        if x!=nil{return scopedSourceVarValue{tag:"Val",id:x.Id,typ:x.Typ_},true}
    }
    return scopedSourceVarValue{},false
}

// Class discrimination and reference fast path precede field evaluation.
// Unknown representations are not evidence of inequality.
func ScopedSourceInternalVarEqual(a,b Var)(bool,bool){
    l,ok:=scopedSourceVarProduct(a);r,known:=scopedSourceVarProduct(b)
    if !ok||!known{return false,false}
    if a==b{return true,true}
    if l.tag!=r.tag{return false,true}
    if l.tag=="In"{
        return ScopedSourceParameterInEqual(a.(*ParameterIn),b.(*ParameterIn))
    }
    if l.tag=="GlobalVar"{
        same,known:=ScopedSourceInternalProxyEqual(l.name,r.name)
        if !known||!same{return same,known}
    }else{
        if !utf8.ValidString(l.id)||!utf8.ValidString(r.id){return false,false}
        if l.id!=r.id{return false,true}
    }
    return ScopedSourceInternalTypeEqual(l.typ,r.typ)
}

// All admitted concrete Vars are retained pointer occurrences.
func ScopedSourceInternalVarSame(a,b Var)(bool,bool){
    if _,ok:=scopedSourceVarProduct(a);!ok{return false,false}
    if _,ok:=scopedSourceVarProduct(b);!ok{return false,false}
    return a==b,true
}

func ScopedSourceInternalVarHash(v Var)(uint32,bool){
    p,ok:=scopedSourceVarProduct(v)
    if !ok{return 0,false}
    if p.tag=="In"{return ScopedSourceParameterInHash(v.(*ParameterIn))}
    var first uint32
    if p.tag=="GlobalVar"{
        first,ok=ScopedSourceInternalProxyHash(p.name)
    }else{
        first,ok=util.ScalaUTF16StringHash(p.id)
    }
    if !ok{return 0,false}
    typ,ok:=ScopedSourceInternalTypeHash(p.typ)
    if !ok{return 0,false}
    return util.ScalaCaseClassValueHash(p.tag,first,typ)
}
