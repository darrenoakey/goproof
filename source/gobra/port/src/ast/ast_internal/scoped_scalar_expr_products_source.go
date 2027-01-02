// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:1167–1186, GoString.scala and NumBase.scala.
// Exact scalar constructor products, not arbitrary/composite Expr equality.
package internal

import (
    "hash/maphash"

    "gobra-direct/util"
)

func scopedSourceScalarExprProduct(e Expr)(string,[]any,bool){
    switch x:=e.(type){
    case *DfltVal:
        if x!=nil{return "DfltVal",[]any{x.Typ},true}
    case *IntLit:
        if x!=nil{return "IntLit",[]any{x.V,x.Kind,x.Base},true}
    case *PermLit:
        if x!=nil{return "PermLit",[]any{x.Dividend,x.Divisor},true}
    case *BoolLit:
        if x!=nil{return "BoolLit",[]any{x.B},true}
    case *StringLit:
        if x!=nil{return "StringLit",[]any{x.S},true}
    case *NilLit:
        if x!=nil{return "NilLit",[]any{x.Typ},true}
    }
    return "",nil,false
}

func scopedSourceScalarNumBaseAdmitted(base util.NumBase)bool{
    switch base{
    case util.Binary,util.Octal,util.Hexadecimal,util.Decimal:return true
    default:return false
    }
}

// NumBase is a sealed ordinary class with four singleton objects; the
// admitted enum is the one-to-one identity carrier. GoString equality is
// immutable signed-byte-vector value equality, not Unicode decoding.
func scopedSourceScalarExprComponentEqual(a,b any)(bool,bool){
    switch x:=a.(type){
    case util.NumBase:
        y,ok:=b.(util.NumBase)
        if !ok{return false,true}
        if !scopedSourceScalarNumBaseAdmitted(x)||!scopedSourceScalarNumBaseAdmitted(y){return false,false}
        return x==y,true
    case util.GoString:
        y,ok:=b.(util.GoString)
        return ok&&x.Equals(y),true
    default:
        // The remaining exact product fields are BigInt, IntegerKind,
        // Boolean and internal Type, all covered by the existing source law.
        return scopedSourceTypeComponentEqual(a,b)
    }
}

func ScopedSourceScalarExprEqual(a,b Expr)(bool,bool){
    l,x,lk:=scopedSourceScalarExprProduct(a);r,y,rk:=scopedSourceScalarExprProduct(b)
    if !lk||!rk{return false,false}
    if a==b{return true,true}
    if l!=r{return false,true}
    for i,v:=range x{
        same,known:=scopedSourceScalarExprComponentEqual(v,y[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func ScopedSourceScalarExprSame(a,b Expr)(bool,bool){
    if _,_,ok:=scopedSourceScalarExprProduct(a);!ok{return false,false}
    if _,_,ok:=scopedSourceScalarExprProduct(b);!ok{return false,false}
    return a==b,true
}

func scopedSourceScalarExprComponentHash(v any)(uint32,bool){
    switch x:=v.(type){
    case util.NumBase:
        if !scopedSourceScalarNumBaseAdmitted(x){return 0,false}
        // Same source singleton identity witness as the existing frontend
        // receiver and NameManager products; no numeric JVM hash claim.
        return uint32(maphash.Comparable(util.ScalaSourceObjectIdentitySeed(),x)),true
    case util.GoString:
        return uint32(x.HashCode()),true
    default:
        return scopedSourceTypeComponentHash(v)
    }
}

func ScopedSourceScalarExprHash(e Expr)(uint32,bool){
    tag,fields,ok:=scopedSourceScalarExprProduct(e)
    if !ok{return 0,false}
    hashes:=make([]uint32,0,len(fields))
    for _,field:=range fields{
        h,known:=scopedSourceScalarExprComponentHash(field)
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaCaseClassValueHash(tag,hashes...)
}
