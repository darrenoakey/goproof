// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra SymbolTable.scala:286, Ast.scala:876,1368-1377 and
// MemberResolution.scala:135-146, pinned baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant structural product support for DomainFunction members. No active
// collection, name-reference, context or attribute-cache changes.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
)

// Retain the two actual source AST constructor operands. The original
// DomainFunction(decl,domain,context) has no primitive constructor fields.
// An actual domain can contain arbitrary source-proven axiom expressions;
// do not eagerly precompute the old bounded syntax descriptor.
type scalaDomainFunctionProduct struct {
    declaration *ast.PDomainFunction
    domain *ast.PDomainType
    owner *TypeInfoImpl
}

func scalaDomainFunctionDescribe(member *st.DomainFunction) (scalaDomainFunctionProduct,bool) {
    if member==nil||member.Decl==nil||member.Domain==nil{return scalaDomainFunctionProduct{},false}
    owner,ok:=scalaReceiverOwnerIdentity(member.Context());if !ok{return scalaDomainFunctionProduct{},false}
    return scalaDomainFunctionProduct{declaration:member.Decl,domain:member.Domain,owner:owner},true
}

func scalaDomainFunctionEqual(left,right *st.DomainFunction) (equal,known bool) {
    l,lok:=scalaDomainFunctionDescribe(left)
    r,rok:=scalaDomainFunctionDescribe(right)
    if !lok||!rok{return false,false}
    if left==right{return true,true}
    equal,known=ast.ScopedAstExactProductEqual(l.declaration,r.declaration)
    if !known||!equal{return equal,known}
    equal,known=ast.ScopedAstExactProductEqual(l.domain,r.domain)
    if !known||!equal{return equal,known}
    return l.owner==r.owner,true
}

func scalaDomainFunctionHash(member *st.DomainFunction) (uint32,bool) {
    m,ok:=scalaDomainFunctionDescribe(member);if !ok{return 0,false}
    domain:=ast.NewSourceNameManagerKeyHashDomain()
    decl,ok:=domain.Hash(m.declaration);if !ok{return 0,false}
    enclosing,ok:=domain.Hash(m.domain);if !ok{return 0,false}
    owner,ok:=scalaReceiverOwnerIdentityHash(m.owner);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("DomainFunction",decl,enclosing,owner)
}
