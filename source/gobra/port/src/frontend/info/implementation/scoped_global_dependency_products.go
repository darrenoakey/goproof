// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 SymbolTable.scala:
// GlobalVariable, Function, MethodImpl, MethodSpec. Actual source structural product
// prerequisite for DependencyAnalysis Seq.contains and ProgramTyping Set.
// No collection replacement or public query activation.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
)

// Exact source object identity is only an equality fast path, not an
// inequality shortcut for different pointers. Admit concrete nonnil
// translated case classes; arbitrary interfaces have no identity contract.
func scopedGlobalDependencyClass(e st.Regular) (string,bool) {
    switch v:=e.(type) {
    case *st.GlobalVariable:
        if v!=nil&&v.Decl!=nil&&v.Idx>=0&&v.Idx<v.Decl.Left.Len()&&int64(v.Idx)<=int64(1<<31-1)&&(v.ExpOpt.IsDefined()||v.TypOpt.IsDefined()) { return "GlobalVariable",true }
    case *st.Function:
        if v!=nil&&v.Decl!=nil { return "Function",true }
    case *st.MethodImpl:
        if v!=nil&&v.Decl!=nil { return "MethodImpl",true }
    case *st.MethodSpec:
        if v!=nil&&v.Spec!=nil&&v.ItfDef!=nil { return "MethodSpec",true }
    }
    return "",false
}

func scopedGlobalDependencySame(l,r st.Regular) (bool,bool) {
    a,aok:=scopedGlobalDependencyClass(l); b,bok:=scopedGlobalDependencyClass(r)
    if !aok||!bok { return false,false }
    return a==b&&l==r,true
}

// Source constructor-field Option products. No eager descriptor or
// fallback hash; preserve None/Some before recursive actual AST equality.
func scopedGlobalSourceOptionEqual[T ast.PNode](a,b ast.SourceAstOption[T])(bool,bool){
    if a.IsDefined()!=b.IsDefined(){return false,true}
    if a.IsEmpty(){return true,true}
    return ast.ScopedAstExactProductEqual(a.Get(),b.Get())
}
func scopedGlobalSourceOptionHash[T ast.PNode](domain *ast.SourceNameManagerKeyHashDomain,a ast.SourceAstOption[T])(uint32,bool){
    if a.IsEmpty(){return util.ScalaCaseClassValueHash("None")}
    h,known:=domain.Hash(a.Get());if !known{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}
func scopedGlobalSourceBoolHash(v bool)uint32{
    if v{return 1231}
    return 1237
}

func scopedGlobalDependencyEqualKnown(l,r st.Regular) (bool,bool) {
    aclass,aok:=scopedGlobalDependencyClass(l); bclass,bok:=scopedGlobalDependencyClass(r)
    if !aok||!bok { return false,false }
    if aclass!=bclass { return false,true }
    if l==r { return true,true }
    switch a:=l.(type){
    case *st.GlobalVariable:
        b:=r.(*st.GlobalVariable)
        // Scala generated equals checks primitive constructor fields first,
        // in declaration order, then the four reference fields in order.
        if a.Idx!=b.Idx||a.Ghost()!=b.Ghost()||a.Addressable()!=b.Addressable()||
            a.IsSingleModeDecl!=b.IsSingleModeDecl{return false,true}
        equal,known:=ast.ScopedAstExactProductEqual(a.Decl,b.Decl)
        if !known||!equal{return equal,known}
        equal,known=scopedGlobalSourceOptionEqual(a.ExpOpt,b.ExpOpt)
        if !known||!equal{return equal,known}
        equal,known=scopedGlobalSourceOptionEqual(a.TypOpt,b.TypOpt)
        if !known||!equal{return equal,known}
        return scalaReceiverOwnerIdentityEqual(a.Context(),b.Context())
    case *st.Function:
        b:=r.(*st.Function)
        if a.Ghost()!=b.Ghost(){return false,true}
        equal,known:=ast.ScopedAstExactProductEqual(a.Decl,b.Decl)
        if !known||!equal{return equal,known}
        return scalaReceiverOwnerIdentityEqual(a.Context(),b.Context())
    case *st.MethodImpl:
        return scalaMethodMemberEqual(a,r.(*st.MethodImpl))
    case *st.MethodSpec:
        return scalaMethodMemberEqual(a,r.(*st.MethodSpec))
    default:return false,false
    }
}

func scopedGlobalDependencyHashKnown(e st.Regular) (uint32,bool) {
    if _,known:=scopedGlobalDependencyClass(e);!known{return 0,false}
    switch v:=e.(type){
    case *st.GlobalVariable:
        domain:=ast.NewSourceNameManagerKeyHashDomain()
        decl,known:=domain.Hash(v.Decl);if !known{return 0,false}
        exp,known:=scopedGlobalSourceOptionHash(domain,v.ExpOpt);if !known{return 0,false}
        typ,known:=scopedGlobalSourceOptionHash(domain,v.TypOpt);if !known{return 0,false}
        owner,known:=scalaReceiverOwnerIdentityHash(v.Context());if !known{return 0,false}
        return util.ScalaCaseClassValueHash("GlobalVariable",decl,uint32(v.Idx),exp,typ,
            scopedGlobalSourceBoolHash(v.Ghost()),scopedGlobalSourceBoolHash(v.Addressable()),
            scopedGlobalSourceBoolHash(v.IsSingleModeDecl),owner)
    case *st.Function:
        domain:=ast.NewSourceNameManagerKeyHashDomain()
        decl,known:=domain.Hash(v.Decl);if !known{return 0,false}
        owner,known:=scalaReceiverOwnerIdentityHash(v.Context());if !known{return 0,false}
        return util.ScalaCaseClassValueHash("Function",decl,scopedGlobalSourceBoolHash(v.Ghost()),owner)
    case *st.MethodImpl:
        return scalaMethodMemberHash(v)
    case *st.MethodSpec:
        return scalaMethodMemberHash(v)
    default:return 0,false
    }
}
