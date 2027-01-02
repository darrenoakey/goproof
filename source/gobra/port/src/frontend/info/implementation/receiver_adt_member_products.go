// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source Gobra SymbolTable.scala:297-320, Ast.scala:214,761-763,1362-1364,
// MemberResolution.scala:84-129 at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant structural products for actual ADT member and constructor values.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
)

func adtFieldDeclaration(f *ast.PFieldDecl) (methodSyntaxProduct,bool) {
    if f==nil{return methodSyntaxProduct{},false}
    id,ok:=methodIDDef(f.Id);if !ok{return methodSyntaxProduct{},false}
    typ,ok:=methodType(f.Typ);if !ok{return methodSyntaxProduct{},false}
    return methodCase("PFieldDecl",id,typ),true
}
func adtClauseDeclaration(c *ast.PAdtClause) (methodSyntaxProduct,bool) {
    if c==nil{return methodSyntaxProduct{},false}
    id,ok:=methodIDDef(c.Id);if !ok{return methodSyntaxProduct{},false}
    groups:=make([]methodSyntaxProduct,0,c.Args.Len())
    for _,group:=range c.Args.Values(){
        if group==nil{return methodSyntaxProduct{},false}
        fields:=make([]methodSyntaxProduct,0,group.Fields.Len())
        for _,field:=range group.Fields.Values(){
            v,ok:=adtFieldDeclaration(field);if !ok{return methodSyntaxProduct{},false}
            fields=append(fields,v)
        }
        groups=append(groups,methodCase("PFieldDecls",methodVector(fields)))
    }
    return methodCase("PAdtClause",id,methodVector(groups)),true
}
func adtTypeDeclaration(a *ast.PAdtType) (methodSyntaxProduct,bool) {
    if a==nil{return methodSyntaxProduct{},false}
    clauses:=make([]methodSyntaxProduct,0,a.Clauses.Len())
    for _,clause:=range a.Clauses.Values(){
        v,ok:=adtClauseDeclaration(clause);if !ok{return methodSyntaxProduct{},false}
        clauses=append(clauses,v)
    }
    return methodCase("PAdtType",methodVector(clauses)),true
}
func adtNamedTypeDeclaration(d *ast.PTypeDef) (methodSyntaxProduct,bool) {
    if d==nil{return methodSyntaxProduct{},false}
    a,ok:=d.Right.(*ast.PAdtType);if !ok{return methodSyntaxProduct{},false}
    rhs,ok:=adtTypeDeclaration(a);if !ok{return methodSyntaxProduct{},false}
    lhs,ok:=methodIDDef(d.Left);if !ok{return methodSyntaxProduct{},false}
    return methodCase("PTypeDef",rhs,lhs),true
}

// The three actual SymbolTable.scala:297–320 value products retain
// their original AST fields and concrete owner. Older bounded type
// descriptors above remain for the separate diagnostic preview only.
type scalaAdtMemberProduct struct {
    class string
    declaration ast.PNode
    typeDeclaration *ast.PTypeDef
    adtType *ast.PAdtType
    owner *TypeInfoImpl
}
func scalaAdtMemberDescribe(m st.TypeMember) (scalaAdtMemberProduct,bool) {
    var zero scalaAdtMemberProduct
    var out scalaAdtMemberProduct
    var context st.ContextualTypeContext
    switch x:=m.(type){
    case *st.AdtClause:
        if x==nil||x.Decl==nil{return zero,false}
        out.class,out.declaration,out.typeDeclaration,context="AdtClause",x.Decl,x.TypeDecl,x.Context()
    case *st.AdtDestructor:
        if x==nil||x.Decl==nil||x.AdtType==nil{return zero,false}
        out.class,out.declaration,out.typeDeclaration,out.adtType,context="AdtDestructor",x.Decl,x.TypeDecl,x.AdtType,x.Context()
    case *st.AdtDiscriminator:
        if x==nil||x.Decl==nil||x.AdtType==nil{return zero,false}
        out.class,out.declaration,out.typeDeclaration,out.adtType,context="AdtDiscriminator",x.Decl,x.TypeDecl,x.AdtType,x.Context()
    default:return zero,false
    }
    if out.typeDeclaration==nil{return zero,false}
    // The actual ADT producer supplies its named ADT declaration; the
    // AdtClause case class itself also requires the ADT right-hand type.
    if a,ok:=out.typeDeclaration.Right.(*ast.PAdtType);!ok||a==nil{return zero,false}
    owner,ok:=scalaReceiverOwnerIdentity(context);if !ok{return zero,false}
    out.owner=owner
    return out,true
}
func scalaAdtMemberEqual(left,right st.TypeMember) (bool,bool) {
    l,lok:=scalaAdtMemberDescribe(left);r,rok:=scalaAdtMemberDescribe(right)
    if !lok||!rok{return false,false}
    if left==right{return true,true}
    if l.class!=r.class{return false,true}
    same,known:=ast.ScopedAstExactProductEqual(l.declaration,r.declaration)
    if !known||!same{return same,known}
    same,known=ast.ScopedAstExactProductEqual(l.typeDeclaration,r.typeDeclaration)
    if !known||!same{return same,known}
    if l.adtType!=nil{
        same,known=ast.ScopedAstExactProductEqual(l.adtType,r.adtType)
        if !known||!same{return same,known}
    }
    return l.owner==r.owner,true
}
func scalaAdtMemberHash(member st.TypeMember) (uint32,bool) {
    m,ok:=scalaAdtMemberDescribe(member);if !ok{return 0,false}
    domain:=ast.NewSourceNameManagerKeyHashDomain()
    decl,ok:=domain.Hash(m.declaration);if !ok{return 0,false}
    named,ok:=domain.Hash(m.typeDeclaration);if !ok{return 0,false}
    fields:=[]uint32{decl,named}
    // AdtClause has no extra adtDecl or fields constructor operands.
    if m.adtType!=nil{
        adt,ok:=domain.Hash(m.adtType);if !ok{return 0,false}
        fields=append(fields,adt)
    }
    owner,ok:=scalaReceiverOwnerIdentityHash(m.owner);if !ok{return 0,false}
    fields=append(fields,owner)
    return util.ScalaCaseClassValueHash(m.class,fields...)
}
