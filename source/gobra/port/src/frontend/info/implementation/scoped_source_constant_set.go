// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// SymbolTable.scala:107, IdTyping.scala:isNotCyclic.
// Actual selected immutable Set[Entity] product prerequisites.
package implementation

import (
    "reflect"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
)

// The actual scoped defEntity constructs the concrete SingleConstant. This
// product law is private to source traversal of that owner, not arbitrary
// entity input. Context has its own existing native source identity domain.
func scopedSourceConstantBound(c *st.SingleConstant)bool{
    if c==nil||c.Decl()==nil||c.IdDef==nil||c.Exp==nil{return false}
    _,known:=scalaReceiverOwnerIdentity(c.Context())
    return known
}
func scopedSourceConstantProductEqual(a,b *st.SingleConstant)(bool,bool){
    if !scopedSourceConstantBound(a)||!scopedSourceConstantBound(b){return false,false}
    if a==b{return true,true}
    // Scala generated equals: primitive constructor field before reference fields.
    if a.Ghost()!=b.Ghost(){return false,true}
    equal,known:=ast.ScopedAstExactProductEqual(a.Decl(),b.Decl());if !known||!equal{return equal,known}
    equal,known=ast.ScopedAstExactProductEqual(a.IdDef,b.IdDef);if !known||!equal{return equal,known}
    equal,known=ast.ScopedAstExactProductEqual(a.Exp,b.Exp);if !known||!equal{return equal,known}
    equal,known=scopedGlobalSourceOptionEqual(a.Opt,b.Opt);if !known||!equal{return equal,known}
    return scalaReceiverOwnerIdentityEqual(a.Context(),b.Context())
}
func scopedSourceConstantProductHash(c *st.SingleConstant)(uint32,bool){
    if !scopedSourceConstantBound(c){return 0,false}
    domain:=ast.NewSourceNameManagerKeyHashDomain()
    decl,known:=domain.Hash(c.Decl());if !known{return 0,false}
    id,known:=domain.Hash(c.IdDef);if !known{return 0,false}
    exp,known:=domain.Hash(c.Exp);if !known{return 0,false}
    opt,known:=scopedGlobalSourceOptionHash(domain,c.Opt);if !known{return 0,false}
    ctx,known:=scalaReceiverOwnerIdentityHash(c.Context());if !known{return 0,false}
    return util.ScalaCaseClassValueHash("SingleConstant",decl,id,exp,opt,scopedGlobalSourceBoolHash(c.Ghost()),ctx)
}

// Compact immutable Set query equality can compare unlike concrete
// case-class classes without hashing. Never accept arbitrary implementors.
// After CHAMP promotion only independently qualified product hashes are
// available; other query classes remain a source technical refusal.
func scopedSourceConstantSetConcrete(e st.Entity)bool{
    switch e.(type){
    case *st.SingleConstant,*st.MultipleEntity,*st.UnknownEntity,*st.ErrorMsgEntity,
      *st.Function,*st.Closure,*st.SingleLocalVariable,*st.MultiLocalVariable,*st.GlobalVariable,
      *st.Wildcard,*st.InParameter,*st.ReceiverParameter,*st.OutParameter,*st.TypeSwitchVariable,
      *st.RangeVariable,*st.RangeEnumerateVariable,*st.NamedType,*st.TypeAlias,*st.Field,*st.Embbed,
      *st.MethodImpl,*st.MethodSpec,*st.Import,*st.FPredicate,*st.ClosureSpec,*st.BoundVariable,
      *st.MPredicateImpl,*st.MPredicateSpec,*st.DomainFunction,*st.MatchVariable,*st.AdtClause,
      *st.AdtDestructor,*st.AdtDiscriminator,*st.BuiltInFunction,*st.BuiltInMethod,
      *st.BuiltInFPredicate,*st.BuiltInMPredicate,*st.BuiltInType,*st.Label:
        // Exact concrete pointer families above; only reject typed nil.
        return !reflect.ValueOf(e).IsNil()
    default:return false
    }
}
func scopedSourceConstantSetEqual(l,r st.Entity)(bool,bool){
    if !scopedSourceConstantSetConcrete(l)||!scopedSourceConstantSetConcrete(r){return false,false}
    a,aok:=l.(*st.SingleConstant);b,bok:=r.(*st.SingleConstant)
    if aok&&bok{return scopedSourceConstantProductEqual(a,b)}
    // Stored set members are exclusively actual SingleConstant instances.
    if aok!=bok{return false,true}
    return false,false
}
func scopedSourceConstantSetSame(l,r st.Entity)(bool,bool){
    a,aok:=l.(*st.SingleConstant);b,bok:=r.(*st.SingleConstant)
    if !aok||!bok||!scopedSourceConstantBound(a)||!scopedSourceConstantBound(b){return false,false}
    return a==b,true
}
func scopedSourceConstantSetHash(e st.Entity)(uint32,bool){
    if !scopedSourceConstantSetConcrete(e){return 0,false}
    switch x:=e.(type){
    case *st.SingleConstant:return scopedSourceConstantProductHash(x)
    case *st.UnknownEntity:return util.ScalaCaseClassValueHash("UnknownEntity")
    case *st.MultipleEntity:return util.ScalaCaseClassValueHash("MultipleEntity")
    case *st.GlobalVariable,*st.Function,*st.MethodImpl,*st.MethodSpec:
        return scopedGlobalDependencyHashKnown(x.(st.Regular))
    default:return 0,false
    }
}
func scopedSourceConstantSingleton(c *st.SingleConstant)scalachamp.Set[st.Entity]{
    if !scopedSourceConstantBound(c){panic(scopedReceiverCollectionUnavailable{stage:"source SingleConstant constructor product"})}
    ops,known:=scalachamp.NewOps(scopedSourceConstantSetHash,scopedSourceConstantSetEqual,scopedSourceConstantSetSame)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"source cyclic Entity Set operations"})}
    set,known:=scalachamp.Empty(ops,scalachamp.SetFactory)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"source cyclic Entity Set.empty"})}
    set,known=set.Add(c)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"source cyclic Entity Set singleton"})}
    return set
}
