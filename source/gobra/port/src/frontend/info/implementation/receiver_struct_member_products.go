// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra SymbolTable.scala, Ast.scala, baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant source product laws for actual Field and Embbed members; retain
// their full constructor syntax and owner identity, demand source laws only
// when the actual collection requests equality/hash.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
)

type scalaStructMemberProduct struct {
    class string
    declaration ast.PNode
    ghost bool
    owner *TypeInfoImpl
}
func scalaStructMemberDescribe(m st.TypeMember) (scalaStructMemberProduct,bool) {
    var out scalaStructMemberProduct
    switch member:=m.(type){
    case *st.Field:
        if member==nil||member.Decl==nil||member.Decl.Id==nil{return out,false}
        owner,ok:=scalaReceiverOwnerIdentity(member.Context());if !ok{return out,false}
        return scalaStructMemberProduct{class:"Field",declaration:member.Decl,ghost:member.Ghost(),owner:owner},true
    case *st.Embbed:
        if member==nil||member.Decl==nil||member.Decl.Id==nil{return out,false}
        owner,ok:=scalaReceiverOwnerIdentity(member.Context());if !ok{return out,false}
        return scalaStructMemberProduct{class:"Embbed",declaration:member.Decl,ghost:member.Ghost(),owner:owner},true
    default:return out,false
    }
}

// SymbolTable.scala:189,193 generated case class equals: concrete object
// identity/class, primitive ghost flag first, then the source declaration
// product and exact owner reference. A field type can be arbitrary valid
// source syntax (map, slice, function, etc.), not only a primitive/name.
func scalaStructMemberEqual(left,right st.TypeMember) (bool,bool) {
    l,lok:=scalaStructMemberDescribe(left)
    r,rok:=scalaStructMemberDescribe(right)
    if !lok||!rok{return false,false}
    if left==right{return true,true}
    if l.class!=r.class||l.ghost!=r.ghost{return false,true}
    same,known:=ast.ScopedAstExactProductEqual(l.declaration,r.declaration)
    if !known||!same{return same,known}
    return l.owner==r.owner,true
}

// Source Field(decl,ghost,context) and Embbed(decl,ghost,context) hash
// declaration order. The actual PFieldDecl and PEmbeddedDecl products
// use their respective source first-list field order within AST hashing.
func scalaStructMemberHash(member st.TypeMember) (uint32,bool) {
    m,ok:=scalaStructMemberDescribe(member);if !ok{return 0,false}
    domain:=ast.NewSourceNameManagerKeyHashDomain()
    decl,ok:=domain.Hash(m.declaration);if !ok{return 0,false}
    ghost:=uint32(1237)
    if m.ghost{ghost=1231}
    owner,ok:=scalaReceiverOwnerIdentityHash(m.owner);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash(m.class,decl,ghost,owner)
}
