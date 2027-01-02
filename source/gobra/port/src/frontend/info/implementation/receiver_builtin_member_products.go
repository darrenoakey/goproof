// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Sources: SymbolTable.scala:343,347, MemberResolution.scala:161-199,
// Ast.scala:43-97, Source.scala:30-46 and Kiama 2.3.0 Messaging.scala.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant exact admitted subset of the real receiver built-in products.
// Arbitrary PPackage syntax is NOT supported; unsupported products refuse
// without entering a live owner or comparing displayed/hashed AST substitutes.
package implementation

import (
    "hash/maphash"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
)

type builtinReceiverPackage struct {
    clause, programs methodSyntaxProduct
    positions *ast.PositionManager
    infoID string
}
type builtinReceiverMember struct {
    tag string
    pkg builtinReceiverPackage
}

func builtinPackageClause(p *ast.PPackageClause) (methodSyntaxProduct,bool) {
    if p==nil||p.ID==nil{return methodSyntaxProduct{},false}
    id,ok:=methodIdentifier("PPkgDef",string(p.ID.Name));if !ok{return methodSyntaxProduct{},false}
    return methodCase("PPackageClause",id),true
}
func builtinDefLikeID(id ast.PDefLikeId) (methodSyntaxProduct,bool) {
    switch p:=id.(type){
    case *ast.PIdnDef:return methodIDDef(p)
    case *ast.PWildcard:if p!=nil{return methodCase("PWildcard"),true}
    }
    return methodSyntaxProduct{},false
}
func builtinDefLikeIDs(ids []ast.PDefLikeId) (methodSyntaxProduct,bool) {
    fields:=make([]methodSyntaxProduct,0,len(ids))
    for _,id:=range ids{v,ok:=builtinDefLikeID(id);if !ok{return methodSyntaxProduct{},false};fields=append(fields,v)}
    return methodVector(fields),true
}
func builtinPackageImport(i ast.PImport) (methodSyntaxProduct,bool) {
    switch p:=i.(type){
    case *ast.PExplicitQualifiedImport:
        if p==nil{return methodSyntaxProduct{},false}
        id,ok:=builtinDefLikeID(p.Qualifier);if !ok{return methodSyntaxProduct{},false}
        if _,ok:=util.ScalaUTF16StringHash(p.Path);!ok{return methodSyntaxProduct{},false}
        pres,ok:=methodExpressions(p.Pres.Values());if !ok{return methodSyntaxProduct{},false}
        return methodCase("PExplicitQualifiedImport",id,methodString(p.Path),pres),true
    case *ast.PImplicitQualifiedImport:
        if p==nil{return methodSyntaxProduct{},false}
        if _,ok:=util.ScalaUTF16StringHash(p.Path);!ok{return methodSyntaxProduct{},false}
        pres,ok:=methodExpressions(p.Pres.Values());if !ok{return methodSyntaxProduct{},false}
        return methodCase("PImplicitQualifiedImport",methodString(p.Path),pres),true
    case *ast.PUnqualifiedImport:
        if p==nil{return methodSyntaxProduct{},false}
        if _,ok:=util.ScalaUTF16StringHash(p.Path);!ok{return methodSyntaxProduct{},false}
        pres,ok:=methodExpressions(p.Pres.Values());if !ok{return methodSyntaxProduct{},false}
        return methodCase("PUnqualifiedImport",methodString(p.Path),pres),true
    default:return methodSyntaxProduct{},false
    }
}
func builtinPackageTypeOption(opt ast.SourceAstOption[ast.PType]) (methodSyntaxProduct,bool) {
    if !opt.IsDefined(){return methodCase("None"),true}
    typ,ok:=methodType(opt.Get());if !ok{return methodSyntaxProduct{},false}
    return methodCase("Some",typ),true
}
func builtinPackageMember(member ast.PMember) (methodSyntaxProduct,bool) {
    switch p:=member.(type){
    case *ast.PMethodDecl:return methodDeclaration(p)
    case *ast.PMPredicateDecl:return mpredicateDeclaration(p)
    case *ast.PFunctionDecl:
        if p==nil||p.Result==nil{return methodSyntaxProduct{},false}
        id,ok:=methodIDDef(p.Id);if !ok{return methodSyntaxProduct{},false}
        args,ok:=methodParameters(p.Args.Values());if !ok{return methodSyntaxProduct{},false}
        result,ok:=methodParameters(p.Result.Outs.Values());if !ok{return methodSyntaxProduct{},false}
        spec,ok:=methodSpec(p.Spec);if !ok{return methodSyntaxProduct{},false}
        body,ok:=methodBody(p.Body);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PFunctionDecl",id,args,methodCase("PResult",result),spec,body),true
    case *ast.PFPredicateDecl:
        if p==nil{return methodSyntaxProduct{},false}
        id,ok:=methodIDDef(p.Id);if !ok{return methodSyntaxProduct{},false}
        args,ok:=methodParameters(p.Args.Values());if !ok{return methodSyntaxProduct{},false}
        body,ok:=methodSourceExprOption(p.Body);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PFPredicateDecl",id,args,body),true
    case *ast.PTypeDef:
        if p==nil{return methodSyntaxProduct{},false}
        typ,ok:=methodType(p.Right);if !ok{return methodSyntaxProduct{},false}
        id,ok:=methodIDDef(p.Left);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PTypeDef",typ,id),true
    case *ast.PTypeAlias:
        if p==nil{return methodSyntaxProduct{},false}
        typ,ok:=methodType(p.Right);if !ok{return methodSyntaxProduct{},false}
        id,ok:=methodIDDef(p.Left);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PTypeAlias",typ,id),true
    case *ast.PVarDecl:
        if p==nil{return methodSyntaxProduct{},false}
        typ,ok:=builtinPackageTypeOption(p.Typ);if !ok{return methodSyntaxProduct{},false}
        right,ok:=methodExpressions(p.Right.Values());if !ok{return methodSyntaxProduct{},false}
        left,ok:=builtinDefLikeIDs(p.Left.Values());if !ok{return methodSyntaxProduct{},false}
        addressable:=make([]methodSyntaxProduct,0,p.Addressable.Len())
        for _,a:=range p.Addressable.Values(){addressable=append(addressable,methodBool(a))}
        return methodCase("PVarDecl",typ,right,left,methodVector(addressable)),true
    case *ast.PConstDecl:
        if p==nil{return methodSyntaxProduct{},false}
        specs:=make([]methodSyntaxProduct,0,p.Specs.Len())
        for _,s:=range p.Specs.Values(){
            if s==nil{return methodSyntaxProduct{},false}
            typ,ok:=builtinPackageTypeOption(s.Typ);if !ok{return methodSyntaxProduct{},false}
            right,ok:=methodExpressions(s.Right.Values());if !ok{return methodSyntaxProduct{},false}
            left,ok:=builtinDefLikeIDs(s.Left.Values());if !ok{return methodSyntaxProduct{},false}
            specs=append(specs,methodCase("PConstSpec",typ,right,left))
        }
        return methodCase("PConstDecl",methodVector(specs)),true
    case *ast.PExplicitGhostMember:
        if p==nil{return methodSyntaxProduct{},false}
        // Only the actual admitted source ghostifiable members, not arbitrary
        // or recursively wrapped native interface implementations.
        switch p.Actual.(type){
        case *ast.PMethodDecl,*ast.PFunctionDecl,*ast.PTypeDef,*ast.PTypeAlias,*ast.PVarDecl,*ast.PConstDecl:
        default:return methodSyntaxProduct{},false
        }
        actual,ok:=builtinPackageMember(p.Actual);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PExplicitGhostMember",actual),true
    default:return methodSyntaxProduct{},false
    }
}
func builtinProgram(p *ast.PProgram) (methodSyntaxProduct,bool) {
    if p==nil{return methodSyntaxProduct{},false}
    clause,ok:=builtinPackageClause(p.PackageClause);if !ok{return methodSyntaxProduct{},false}
    invariants:=make([]methodSyntaxProduct,0,p.PkgInvariants.Len())
    for _,i:=range p.PkgInvariants.Values(){
        if i==nil{return methodSyntaxProduct{},false}
        inv,ok:=methodExpr(i.Inv);if !ok{return methodSyntaxProduct{},false}
        invariants=append(invariants,methodCase("PPkgInvariant",inv,methodBool(i.Duplicable)))
    }
    imports:=make([]methodSyntaxProduct,0,p.Imports.Len())
    for _,i:=range p.Imports.Values(){v,ok:=builtinPackageImport(i);if !ok{return methodSyntaxProduct{},false};imports=append(imports,v)}
    friends:=make([]methodSyntaxProduct,0,p.Friends.Len())
    for _,f:=range p.Friends.Values(){
        if f==nil{return methodSyntaxProduct{},false}
        if _,ok:=util.ScalaUTF16StringHash(f.Path);!ok{return methodSyntaxProduct{},false}
        a,ok:=methodExpr(f.Assertion);if !ok{return methodSyntaxProduct{},false}
        friends=append(friends,methodCase("PFriendPkgDecl",methodString(f.Path),a))
    }
    declarations:=make([]methodSyntaxProduct,0,p.Declarations.Len())
    for _,m:=range p.Declarations.Values(){v,ok:=builtinPackageMember(m);if !ok{return methodSyntaxProduct{},false};declarations=append(declarations,v)}
    return methodCase("PProgram",clause,methodVector(invariants),methodVector(imports),methodVector(friends),methodVector(declarations)),true
}
func describeBuiltinReceiverPackage(p *ast.PPackage) (builtinReceiverPackage,bool) {
    var zero builtinReceiverPackage
    if p==nil||p.Positions==nil||p.Info==nil{return zero,false}
    clause,ok:=builtinPackageClause(p.PackageClause);if !ok{return zero,false}
    programs:=make([]methodSyntaxProduct,0,p.Programs.Len())
    for _,program:=range p.Programs.Values(){v,ok:=builtinProgram(program);if !ok{return zero,false};programs=append(programs,v)}
    // PackageInfo is an ordinary class but overrides equality/hash with id.
    // Native exported constructor fields are mutable; refuse inconsistent id.
    id:=p.Info.ID()
    if id!=p.Info.UniquePath+" - "+p.Info.Name{return zero,false}
    if _,ok:=util.ScalaUTF16StringHash(id);!ok{return zero,false}
    return builtinReceiverPackage{clause:clause,programs:methodVector(programs),positions:p.Positions,infoID:id},true
}
func builtinReceiverPackageEqual(l,r builtinReceiverPackage) bool {
    return methodProductEqual(l.clause,r.clause)&&methodProductEqual(l.programs,r.programs)&&l.positions==r.positions&&l.infoID==r.infoID
}
func builtinReceiverPackageHash(p builtinReceiverPackage) (uint32,bool) {
    clause,ok:=methodProductHash(p.clause);if !ok{return 0,false}
    programs,ok:=methodProductHash(p.programs);if !ok{return 0,false}
    if p.positions==nil{return 0,false}
    // PositionManager extends ordinary Kiama Messaging, neither overrides
    // Object equality/hashCode. Same process-local reference law as the
    // independently reviewed TypeInfo owner provider, not an AST pointer
    // shortcut, raw address, or a claim of identical JVM numeric hashes.
    positions:=uint32(maphash.Comparable(util.ScalaSourceObjectIdentitySeed(),p.positions))
    id,ok:=util.ScalaUTF16StringHash(p.infoID);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("PPackage",clause,programs,positions,31+id)
}
func describeBuiltinReceiverMember(tag st.BuiltInMemberTag, rep ast.PNode, owner *TypeInfoImpl, method bool) (*builtinReceiverMember,bool) {
    class,_,isMethod,ok:=st.ReceiverBuiltinTagProduct(tag)
    if !ok||isMethod!=method||owner==nil||owner.tree==nil{return nil,false}
    p,ok:=rep.(*ast.PPackage)
    // Only the representative produced by MemberResolution's receiver vector:
    // tree.root of this exact owner. This is admission, NOT package equality.
    if !ok||p==nil||owner.tree.Root()!=p{return nil,false}
    product,ok:=describeBuiltinReceiverPackage(p);if !ok{return nil,false}
    return &builtinReceiverMember{tag:class,pkg:product},true
}
