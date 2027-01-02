// Pinned Gobra Program.scala:209–218,267–274,289–295,308–318;
// Desugar.scala:357–369,96–109. Dormant source callable products.
package internal

import base "gobra-direct/frontend/info/base"

// Exact tuple has its own identity even when tag and vector compare equal.
// Retain the normalized argument projection; no slice address identity.
type ScopedSourceBuiltInKey struct{
    tag base.BuiltInMemberTag
    args []Type
}
func NewScopedSourceBuiltInKey(tag base.BuiltInMemberTag,args []Type)*ScopedSourceBuiltInKey{
    return &ScopedSourceBuiltInKey{tag:tag,args:args}
}
// Source erased local Map.collect reconstructs (tag,args) as a fresh
// Tuple2 while retaining its actual components. Global category collect
// instead preserves the existing key object.
func CopyScopedSourceBuiltInKey(k *ScopedSourceBuiltInKey)*ScopedSourceBuiltInKey{
    if k==nil{return nil}
    return &ScopedSourceBuiltInKey{tag:k.tag,args:k.args}
}
func ScopedSourceBuiltInKeySame(a,b *ScopedSourceBuiltInKey)(bool,bool){
    if a==nil||b==nil{return false,false}
    return a==b,true
}
func ScopedSourceBuiltInKeyEqual(a,b *ScopedSourceBuiltInKey)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    same,ok:=scopedSourceCallableTagEqual(a.tag,b.tag)
    if !ok||!same{return same,ok}
    return scopedSourceTypeComponentEqual(a.args,b.args)
}
func ScopedSourceBuiltInKeyHash(k *ScopedSourceBuiltInKey)(uint32,bool){
    if k==nil{return 0,false}
    tag,ok:=scopedSourceCallableTagHash(k.tag);if !ok{return 0,false}
    args,ok:=scopedSourceTypeComponentHash(k.args);if !ok{return 0,false}
    return scalaProductHash("Tuple2",[]uint32{tag,args}),true
}
func scopedSourceCallableTagEqual(a,b base.BuiltInMemberTag)(bool,bool){
    x,xok:=base.ScopedSourceCallableTagPrefix(a);y,yok:=base.ScopedSourceCallableTagPrefix(b)
    if !xok||!yok{return false,false}
    return x==y,true
}
func scopedSourceCallableTagHash(tag base.BuiltInMemberTag)(uint32,bool){
    prefix,ok:=base.ScopedSourceCallableTagPrefix(tag);if !ok{return 0,false}
    // Source case-object hashCode is productPrefix.hashCode.
    return javaStringHash(prefix),true
}

// Actual four first parameter lists. Constructor Info is the second list
// and excluded. Member proxy and Type equality are structural source laws.
type scopedSourceBuiltinMemberProduct struct{
    prefix string
    receiver Type
    tag base.BuiltInMemberTag
    proxy Proxy
    args []Type
}
func builtinProduct(m BuiltInMember)(scopedSourceBuiltinMemberProduct,bool){
    switch x:=m.(type){
    case *BuiltInMethod:if x!=nil{return scopedSourceBuiltinMemberProduct{"BuiltInMethod",x.ReceiverT,x.Tag,x.Name,x.ArgsT},true}
    case *BuiltInFunction:if x!=nil{return scopedSourceBuiltinMemberProduct{"BuiltInFunction",nil,x.Tag,x.Name,x.ArgsT},true}
    case *BuiltInMPredicate:if x!=nil{return scopedSourceBuiltinMemberProduct{"BuiltInMPredicate",x.ReceiverT,x.Tag,x.Name,x.ArgsT},true}
    case *BuiltInFPredicate:if x!=nil{return scopedSourceBuiltinMemberProduct{"BuiltInFPredicate",nil,x.Tag,x.Name,x.ArgsT},true}
    }
    return scopedSourceBuiltinMemberProduct{},false
}
func ScopedSourceBuiltinMemberSame(a,b BuiltInMember)(bool,bool){
    if _,ok:=builtinProduct(a);!ok{return false,false}
    if _,ok:=builtinProduct(b);!ok{return false,false}
    return a==b,true
}
func ScopedSourceBuiltinMemberEqual(a,b BuiltInMember)(bool,bool){
    x,xok:=builtinProduct(a);y,yok:=builtinProduct(b)
    if !xok||!yok{return false,false}
    if a==b{return true,true}
    if x.prefix!=y.prefix{return false,true}
    if x.prefix=="BuiltInMethod"||x.prefix=="BuiltInMPredicate"{
        same,ok:=ScopedSourceInternalTypeEqual(x.receiver,y.receiver);if !ok||!same{return same,ok}
    }
    same,ok:=scopedSourceCallableTagEqual(x.tag,y.tag);if !ok||!same{return same,ok}
    same,ok=ScopedSourceInternalProxyEqual(x.proxy,y.proxy);if !ok||!same{return same,ok}
    return scopedSourceTypeComponentEqual(x.args,y.args)
}
func ScopedSourceBuiltinMemberHash(a BuiltInMember)(uint32,bool){
    x,ok:=builtinProduct(a);if !ok{return 0,false}
    hashes:=make([]uint32,0,4)
    if x.prefix=="BuiltInMethod"||x.prefix=="BuiltInMPredicate"{
        h,ok:=ScopedSourceInternalTypeHash(x.receiver);if !ok{return 0,false}
        hashes=append(hashes,h)
    }
    tag,ok:=scopedSourceCallableTagHash(x.tag);if !ok{return 0,false}
    proxy,ok:=ScopedSourceInternalProxyHash(x.proxy);if !ok{return 0,false}
    args,ok:=scopedSourceTypeComponentHash(x.args);if !ok{return 0,false}
    hashes=append(hashes,tag,proxy,args)
    return scalaProductHash(x.prefix,hashes),true
}
