// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Gobra Program.scala:180,1378–1657 and TypeBounds.scala.
// Dormant internal Type product source domain for immutable Set/Map;
// distinct from Type.compare (Names.serializeType) and equalsWithoutMod.
// No rendering-based keys, reflection or active ordinary table mutation.
package internal

import (
    "math/big"
    "unicode/utf8"

    "gobra-direct/theory"
    "gobra-direct/util"
)

// The exact first parameter lists of the sealed Type products. Derived
// PrettyType parameters, markers and Field's second info list are excluded.
// Vectors here are considered only for structural equality/hash, not identity.
func scopedSourceTypeProduct(t Type)(string,[]any,bool) {
    switch x:=t.(type){
    case *BoolT: if x==nil{return "",nil,false}; return "BoolT",[]any{x.Addressability},true
    case *IntT: if x==nil{return "",nil,false}; return "IntT",[]any{x.Addressability,x.Kind},true
    case *Float32T: if x==nil{return "",nil,false}; return "Float32T",[]any{x.Addressability},true
    case *Float64T: if x==nil{return "",nil,false}; return "Float64T",[]any{x.Addressability},true
    case *StringT: if x==nil{return "",nil,false}; return "StringT",[]any{x.Addressability},true
    case *VoidT: if x!=VoidTSingleton{return "",nil,false}; return "VoidT",nil,true
    case *FunctionT:
        if x==nil{return "",nil,false}
        if x.sourceTypeVectors!=nil{
            args,res,known:=x.ScopedSourceFunctionTypeVectors();if !known{return "",nil,false}
            return "FunctionT",[]any{args,res,x.Addressability},true
        }
        return "FunctionT",[]any{x.Args,x.Res,x.Addressability},true
    case *PermissionT: if x==nil{return "",nil,false}; return "PermissionT",[]any{x.Addressability},true
    case *SortT: if x!=SortTSingleton{return "",nil,false}; return "SortT",nil,true
    case *ArrayT: if x==nil{return "",nil,false}; return "ArrayT",[]any{x.Length,x.Elems,x.Addressability},true
    case *SliceT: if x==nil{return "",nil,false}; return "SliceT",[]any{x.Elems,x.Addressability},true
    case *MapT: if x==nil{return "",nil,false}; return "MapT",[]any{x.Keys,x.Values,x.Addressability},true
    case *SequenceT: if x==nil{return "",nil,false}; return "SequenceT",[]any{x.T,x.Addressability},true
    case *SetT: if x==nil{return "",nil,false}; return "SetT",[]any{x.T,x.Addressability},true
    case *MultisetT: if x==nil{return "",nil,false}; return "MultisetT",[]any{x.T,x.Addressability},true
    case *MathMapT: if x==nil{return "",nil,false}; return "MathMapT",[]any{x.Keys,x.Values,x.Addressability},true
    case *OptionT: if x==nil{return "",nil,false}; return "OptionT",[]any{x.T,x.Addressability},true
    case *DefinedT: if x==nil{return "",nil,false}; return "DefinedT",[]any{x.Name,x.Addressability},true
    case *PointerT: if x==nil{return "",nil,false}; return "PointerT",[]any{x.T,x.Addressability},true
    case *TupleT:
        if x==nil{return "",nil,false}
        if x.sourceTypeVector!=nil{
            v,known:=x.ScopedSourceTypeVector();if !known{return "",nil,false}
            return "TupleT",[]any{v,x.Addressability},true
        }
        return "TupleT",[]any{x.Ts,x.Addressability},true
    case *PredT:
        if x==nil{return "",nil,false}
        if x.sourceTypeVector!=nil{
            v,known:=x.ScopedSourceTypeVector();if !known{return "",nil,false}
            return "PredT",[]any{v,x.Addressability},true
        }
        return "PredT",[]any{x.Args,x.Addressability},true
    case *StructT: if x==nil{return "",nil,false}; return "StructT",[]any{x.Fields,x.Ghost,x.Addressability},true
    case *InterfaceT: if x==nil{return "",nil,false}; return "InterfaceT",[]any{x.Name,x.Addressability},true
    case *DomainT: if x==nil{return "",nil,false}; return "DomainT",[]any{x.Name,x.Addressability},true
    case *AdtT: if x==nil{return "",nil,false}; return "AdtT",[]any{x.Name,x.DefinedName,x.Addressability},true
    case *AdtClauseT:
        if x==nil{return "",nil,false}
        if x.sourceFields!=nil{
            v,known:=x.SourceAdtClauseFields()
            if !known{return "",nil,false}
            return "AdtClauseT",[]any{x.Name,x.AdtT,v,x.Addressability},true
        }
        return "AdtClauseT",[]any{x.Name,x.AdtT,x.Fields,x.Addressability},true
    case *ChannelT: if x==nil{return "",nil,false}; return "ChannelT",[]any{x.Elem,x.Addressability},true
    default:return "",nil,false
    }
}

func scopedSourceIntegerKindName(k util.IntegerKind)(string,bool) {
    switch k{
    case util.UnboundedInteger,util.SignedInteger8,util.SignedInteger16,util.DefaultInt,
        util.SignedInteger32,util.Rune,util.SignedInteger64,util.IntWith64Bit,
        util.Byte,util.UnsignedInteger8,util.UnsignedInteger16,util.UnsignedInteger32,
        util.DefaultUInt,util.UnsignedInteger64,util.UIntWith64Bit,util.UIntPtr:
        return k.Name(),true
    default:return "",false
    }
}

func scopedSourceProductEqual(a,b []any)(bool,bool){
    if len(a)!=len(b){return false,true}
    for i,left:=range a{
        same,ok:=scopedSourceTypeComponentEqual(left,b[i])
        if !ok||!same{return same,ok}
    }
    return true,true
}

func scopedSourceTypeComponentEqual(a,b any)(bool,bool){
    switch x:=a.(type){
    case Type:
        y,ok:=b.(Type);if !ok{return false,true}
        return ScopedSourceInternalTypeEqual(x,y)
    case string:
        y,ok:=b.(string);if !ok{return false,true}
        if !utf8.ValidString(x)||!utf8.ValidString(y){return false,false}
        return x==y,true
    case bool:
        y,ok:=b.(bool);return ok&&x==y,true
    case theory.Addressability:
        y,ok:=b.(theory.Addressability);return ok&&x==y,true
    case util.IntegerKind:
        y,ok:=b.(util.IntegerKind);if !ok{return false,true}
        l,lk:=scopedSourceIntegerKindName(x);r,rk:=scopedSourceIntegerKindName(y)
        if !lk||!rk{return false,false}
        return l==r,true
    case *big.Int:
        y,ok:=b.(*big.Int);if !ok{return false,true}
        if x==nil||y==nil{return false,false}
        return x.Cmp(y)==0,true
    case *Field:
        y,ok:=b.(*Field);if !ok{return false,true}
        if x==nil||y==nil{return false,false}
        if x==y{return true,true}
        // Source-generated equals checks primitive ghost before reference fields.
        if x.Ghost!=y.Ghost{return false,true}
        return scopedSourceProductEqual([]any{x.Name,x.Typ},[]any{y.Name,y.Typ})
    case SourceDesugarResultVector[Type]:
        y,ok:=b.(SourceDesugarResultVector[Type]);if !ok{return false,false}
        return sourceInternalTypeVectorEqual(x,y)
    case []Type:
        if _,marked:=b.(SourceDesugarResultVector[Type]);marked{return false,false}
        y,ok:=b.([]Type);if !ok||len(x)!=len(y){return false,true}
        for i,t:=range x{same,known:=ScopedSourceInternalTypeEqual(t,y[i]);if !known||!same{return same,known}}
        return true,true
    case SourceStructFieldsVector:
        y,ok:=b.(SourceStructFieldsVector);if !ok{return false,true}
        return SourceStructFieldsVectorEqual(x,y)
    case []*Field:
        y,ok:=b.([]*Field);if !ok||len(x)!=len(y){return false,true}
        for i,f:=range x{same,known:=scopedSourceTypeComponentEqual(f,y[i]);if !known||!same{return same,known}}
        return true,true
    default:return false,false
    }
}

// Source case-class ==, not source ordering compare==0. Source product
// values are the actual retained internal AST constructor-produced domain.
func ScopedSourceInternalTypeEqual(a,b Type)(bool,bool){
    l,x,lk:=scopedSourceTypeProduct(a);r,y,rk:=scopedSourceTypeProduct(b)
    if !lk||!rk{return false,false}
    if a==b{return true,true}
    if l!=r{return false,true}
    if l=="AdtClauseT"{
        _,leftSource:=x[2].(SourceStructFieldsVector)
        _,rightSource:=y[2].(SourceStructFieldsVector)
        if leftSource!=rightSource{return false,false}
    }
    if l=="StructT"{
        // Source-generated equals checks primitive ghost before fields
        // and addressability. Product hash retains declaration order.
        if x[1].(bool)!=y[1].(bool){return false,true}
        return scopedSourceProductEqual([]any{x[0],x[2]},[]any{y[0],y[2]})
    }
    return scopedSourceProductEqual(x,y)
}

// Source erased reference eq only on the closed native pointer domain.
// No Vector identity inference from a projected Go slice.
func ScopedSourceInternalTypeSame(a,b Type)(bool,bool){
    if _,_,ok:=scopedSourceTypeProduct(a);!ok{return false,false}
    if _,_,ok:=scopedSourceTypeProduct(b);!ok{return false,false}
    return a==b,true
}

func scopedSourceTypedProductHash(tag string,args []any)(uint32,bool){
    hashes:=make([]uint32,0,len(args))
    for _,v:=range args{h,ok:=scopedSourceTypeComponentHash(v);if !ok{return 0,false};hashes=append(hashes,h)}
    return scalaProductHash(tag,hashes),true
}
func scopedSourceTypeComponentHash(v any)(uint32,bool){
    switch x:=v.(type){
    case Type:return ScopedSourceInternalTypeHash(x)
    case string:
        if !utf8.ValidString(x){return 0,false}
        return javaStringHash(x),true
    case bool:
        if x{return 1231,true};return 1237,true
    case theory.Addressability:return javaStringHash(x.String()),true
    case util.IntegerKind:
        name,ok:=scopedSourceIntegerKindName(x);if !ok{return 0,false}
        return scalaCaseClassHash("IntegerKind",name),true
    case *big.Int:
        if x==nil{return 0,false}
        return scalaBigIntHash(x),true
    case *Field:
        if x==nil{return 0,false}
        return scopedSourceTypedProductHash("Field",[]any{x.Name,x.Typ,x.Ghost})
    case SourceDesugarResultVector[Type]:return sourceInternalTypeVectorHash(x)
    case []Type:
        hashes:=make([]uint32,0,len(x))
        for _,t:=range x{h,ok:=ScopedSourceInternalTypeHash(t);if !ok{return 0,false};hashes=append(hashes,h)}
        return scalaVectorHash(hashes),true
    case SourceStructFieldsVector:return SourceStructFieldsVectorHash(x)
    case []*Field:
        hashes:=make([]uint32,0,len(x))
        for _,f:=range x{h,ok:=scopedSourceTypeComponentHash(f);if !ok{return 0,false};hashes=append(hashes,h)}
        return scalaVectorHash(hashes),true
    default:return 0,false
    }
}

// Source Type.## using the existing pinned Scala product, BigInt and Vector
// hash algorithms, but with a closed typed constructor argument projection.
func ScopedSourceInternalTypeHash(t Type)(uint32,bool){
    tag,args,ok:=scopedSourceTypeProduct(t);if !ok{return 0,false}
    if len(args)==0{return javaStringHash(tag),true}
    return scopedSourceTypedProductHash(tag,args)
}
