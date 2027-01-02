// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra SymbolTable.scala MethodImpl/MPredicateImpl and frontend/Ast.scala
// at baa53cceb32035d0edf36bad9f132a92a16d8d06. Dormant value-product domain:
// ordinary named receivers (value/actual/ghost pointer), primitive/named
// parameter types, admitted simple expression/spec/body products, exact owner.
// No global AST hash, no active collection wiring.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
)

// Structural descriptor fields never substitute hashes for equality.
// Each case product has its actual Scala class name and constructor fields.
type methodSyntaxProduct struct {
    tag string
    text string
    flag bool
    syntax scalaReceiverSyntaxName
    typeProduct *scalaReceiverSyntaxProduct
    exprProduct *scalaReceiverArrayExpr
    fields []methodSyntaxProduct
}
func methodCase(tag string,fields ...methodSyntaxProduct) methodSyntaxProduct {return methodSyntaxProduct{tag:tag,fields:fields}}
func methodVector(fields []methodSyntaxProduct) methodSyntaxProduct {return methodCase("$vector",fields...)}
func methodString(s string) methodSyntaxProduct {return methodSyntaxProduct{tag:"$string",text:s}}
func methodBool(b bool) methodSyntaxProduct {return methodSyntaxProduct{tag:"$boolean",flag:b}}
func methodProductEqual(l,r methodSyntaxProduct) bool {
    if l.tag!=r.tag||l.text!=r.text||l.flag!=r.flag||l.syntax!=r.syntax||len(l.fields)!=len(r.fields){return false}
    if l.typeProduct==nil||r.typeProduct==nil{
        if l.typeProduct!=r.typeProduct{return false}
    }else if !scalaReceiverSyntaxProductEqual(*l.typeProduct,*r.typeProduct){return false}
    if !scalaReceiverArrayExprEqual(l.exprProduct,r.exprProduct){return false}
    for i,f:=range l.fields{if !methodProductEqual(f,r.fields[i]){return false}}
    return true
}
func methodProductHash(d methodSyntaxProduct) (uint32,bool) {
    switch d.tag{
    case "$string":return util.ScalaUTF16StringHash(d.text)
    case "$boolean":if d.flag{return 1231,true};return 1237,true
    case "$syntax":return scalaReceiverSyntaxNameHash(d.syntax)
    case "$typeproduct":if d.typeProduct==nil{return 0,false};return scalaReceiverSyntaxProductHash(*d.typeProduct)
    case "$exprproduct":return scalaReceiverArrayExprHash(d.exprProduct)
    }
    hashes:=make([]uint32,0,len(d.fields))
    for _,f:=range d.fields{
        h,ok:=methodProductHash(f);if !ok{return 0,false};hashes=append(hashes,h)
    }
    if d.tag=="$vector"{return util.ScalaVectorValueHash(hashes),true}
    return util.ScalaCaseClassValueHash(d.tag,hashes...)
}
func methodIdentifier(tag,name string) (methodSyntaxProduct,bool) {
    if _,ok:=util.ScalaUTF16StringHash(name);!ok{return methodSyntaxProduct{},false}
    return methodCase(tag,methodString(name)),true
}
func methodIDDef(id *ast.PIdnDef) (methodSyntaxProduct,bool) {
    if id==nil{return methodSyntaxProduct{},false};return methodIdentifier("PIdnDef",id.Name)
}
func methodIDUse(id *ast.PIdnUse) (methodSyntaxProduct,bool) {
    if id==nil{return methodSyntaxProduct{},false};return methodIdentifier("PIdnUse",id.Name)
}
func methodType(t ast.PType) (methodSyntaxProduct,bool) {
    // Normalize only into the already admitted exact syntax product, never
    // the semantic type (which would alias distinct source declarations).
    if n,ok:=scalaReceiverDescribeName(t);ok{return methodSyntaxProduct{tag:"$syntax",syntax:n},true}
    // New package products require ordinary channel/container syntax too.
    // Reuse the already-reviewed structural type product, not semantic type.
    n,ok:=scalaReceiverDescribeProduct(t)
    if !ok{return methodSyntaxProduct{},false}
    return methodSyntaxProduct{tag:"$typeproduct",typeProduct:&n},true
}
func methodRecvType(t ast.PMethodRecvType) (methodSyntaxProduct,bool) {
    var tag string;var operand *ast.PNamedOperand
    switch p:=t.(type){
    case *ast.PMethodReceiveName:
        if p==nil{return methodSyntaxProduct{},false};tag,operand="PMethodReceiveName",p.Typ
    case *ast.PMethodReceiveActualPointer:
        if p==nil{return methodSyntaxProduct{},false};tag,operand="PMethodReceiveActualPointer",p.Typ
    case *ast.PMethodReceiveGhostPointer:
        if p==nil{return methodSyntaxProduct{},false};tag,operand="PMethodReceiveGhostPointer",p.Typ
    default:return methodSyntaxProduct{},false
    }
    typ,ok:=methodType(operand);if !ok{return methodSyntaxProduct{},false}
    return methodCase(tag,typ),true
}
func methodReceiver(r ast.PReceiver) (methodSyntaxProduct,bool) {
    switch p:=r.(type){
    case *ast.PNamedReceiver:
        if p==nil{return methodSyntaxProduct{},false}
        id,ok:=methodIDDef(p.Id);if !ok{return methodSyntaxProduct{},false}
        typ,ok:=methodRecvType(p.Typ);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PNamedReceiver",id,typ,methodBool(p.Addressable)),true
    case *ast.PUnnamedReceiver:
        if p==nil{return methodSyntaxProduct{},false}
        typ,ok:=methodRecvType(p.Typ);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PUnnamedReceiver",typ),true
    default:return methodSyntaxProduct{},false
    }
}
func methodParameter(p ast.PParameter) (methodSyntaxProduct,bool) {
    switch x:=p.(type){
    case *ast.PNamedParameter:
        if x==nil{return methodSyntaxProduct{},false}
        id,ok:=methodIDDef(x.Id);if !ok{return methodSyntaxProduct{},false}
        typ,ok:=methodType(x.Typ);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PNamedParameter",id,typ),true
    case *ast.PUnnamedParameter:
        if x==nil{return methodSyntaxProduct{},false}
        typ,ok:=methodType(x.Typ);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PUnnamedParameter",typ),true
    case *ast.PExplicitGhostParameter:
        if x==nil{return methodSyntaxProduct{},false}
        // PActualParameter's admitted concrete cases cannot contain another
        // ghost wrapper; reject any unsupported native implementation.
        switch x.Actual.(type){case *ast.PNamedParameter,*ast.PUnnamedParameter:default:return methodSyntaxProduct{},false}
        actual,ok:=methodParameter(x.Actual);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PExplicitGhostParameter",actual),true
    default:return methodSyntaxProduct{},false
    }
}
func methodParameters(ps []ast.PParameter) (methodSyntaxProduct,bool) {
    fields:=make([]methodSyntaxProduct,0,len(ps))
    for _,p:=range ps{v,ok:=methodParameter(p);if !ok{return methodSyntaxProduct{},false};fields=append(fields,v)}
    return methodVector(fields),true
}

// Exact concrete leaf products and the independently reviewed arithmetic/
// bitwise/len/cap array-expression syntax family are admitted here. Other
// expressions are unknown, not an approximation from formatted text/hash.
func methodExpr(e ast.PExpression) (methodSyntaxProduct,bool) {
    switch x:=e.(type){
    case *ast.PBoolLit:
        if x==nil{return methodSyntaxProduct{},false};return methodCase("PBoolLit",methodBool(x.Lit)),true
    case *ast.PNilLit:
        if x==nil{return methodSyntaxProduct{},false};return methodCase("PNilLit"),true
    case *ast.PNamedOperand:
        if x==nil{return methodSyntaxProduct{},false}
        id,ok:=methodIDUse(x.Id);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PNamedOperand",id),true
    default:
        product,ok:=scalaReceiverDescribeArrayExpr(e,make(map[ast.PNode]bool))
        if !ok{return methodSyntaxProduct{},false}
        return methodSyntaxProduct{tag:"$exprproduct",exprProduct:product},true
    }
}
func methodExpressions(es []ast.PExpression) (methodSyntaxProduct,bool) {
    fields:=make([]methodSyntaxProduct,0,len(es))
    for _,e:=range es{v,ok:=methodExpr(e);if !ok{return methodSyntaxProduct{},false};fields=append(fields,v)}
    return methodVector(fields),true
}
func methodExprOption(opt ast.AstOption[ast.PExpression]) (methodSyntaxProduct,bool) {
    if !opt.Defined{return methodCase("None"),true}
    e,ok:=methodExpr(opt.Value);if !ok{return methodSyntaxProduct{},false}
    return methodCase("Some",e),true
}
func methodSourceExprOption(opt ast.SourceAstOption[ast.PExpression]) (methodSyntaxProduct,bool) {
    if opt.IsEmpty(){return methodCase("None"),true}
    e,ok:=methodExpr(opt.Get());if !ok{return methodSyntaxProduct{},false}
    return methodCase("Some",e),true
}
func methodClause(c ast.PFunctionSpecClause) (methodSyntaxProduct,bool) {
    var tag string;var expr ast.PExpression
    switch x:=c.(type){
    case *ast.PRequires:if x==nil{return methodSyntaxProduct{},false};tag,expr="PRequires",x.Exp
    case *ast.PPreserves:if x==nil{return methodSyntaxProduct{},false};tag,expr="PPreserves",x.Exp
    case *ast.PEnsures:if x==nil{return methodSyntaxProduct{},false};tag,expr="PEnsures",x.Exp
    default:return methodSyntaxProduct{},false
    }
    e,ok:=methodExpr(expr);if !ok{return methodSyntaxProduct{},false}
    return methodCase(tag,e),true
}
func methodMeasure(m ast.PTerminationMeasure) (methodSyntaxProduct,bool) {
    switch x:=m.(type){
    case *ast.PWildcardMeasure:
        if x==nil{return methodSyntaxProduct{},false}
        cond,ok:=methodSourceExprOption(x.Cond);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PWildcardMeasure",cond),true
    case *ast.PTupleTerminationMeasure:
        if x==nil{return methodSyntaxProduct{},false}
        tuple,ok:=methodExpressions(x.Tuple.Values());if !ok{return methodSyntaxProduct{},false}
        cond,ok:=methodSourceExprOption(x.Cond);if !ok{return methodSyntaxProduct{},false}
        return methodCase("PTupleTerminationMeasure",tuple,cond),true
    default:return methodSyntaxProduct{},false
    }
}
func methodAnnotation(a *ast.PBackendAnnotation) (methodSyntaxProduct,bool) {
    if a==nil{return methodSyntaxProduct{},false}
    if _,ok:=util.ScalaUTF16StringHash(a.Key);!ok{return methodSyntaxProduct{},false}
    vals:=make([]methodSyntaxProduct,0,a.Values.Len())
    for _,s:=range a.Values.Values(){
        if _,ok:=util.ScalaUTF16StringHash(s);!ok{return methodSyntaxProduct{},false}
        vals=append(vals,methodString(s))
    }
    return methodCase("PBackendAnnotation",methodString(a.Key),methodVector(vals)),true
}
func methodSpec(s *ast.PFunctionSpec) (methodSyntaxProduct,bool) {
    if s==nil{return methodSyntaxProduct{},false}
    clauses:=make([]methodSyntaxProduct,0,s.Clauses.Len())
    for _,c:=range s.Clauses.Values(){v,ok:=methodClause(c);if !ok{return methodSyntaxProduct{},false};clauses=append(clauses,v)}
    measures:=make([]methodSyntaxProduct,0,s.TerminationMeasures.Len())
    for _,m:=range s.TerminationMeasures.Values(){v,ok:=methodMeasure(m);if !ok{return methodSyntaxProduct{},false};measures=append(measures,v)}
    annotations:=make([]methodSyntaxProduct,0,s.BackendAnnotations.Len())
    for _,a:=range s.BackendAnnotations.Values(){v,ok:=methodAnnotation(a);if !ok{return methodSyntaxProduct{},false};annotations=append(annotations,v)}
    return methodCase("PFunctionSpec",methodVector(clauses),methodVector(measures),methodVector(annotations),
        methodBool(s.IsPure),methodBool(s.IsTrusted),methodBool(s.IsOpaque),methodBool(s.IsAtomic),methodBool(s.OpensInvs),methodBool(s.MayBeUsedInInit)),true
}
func methodBodyParameterInfo(p *ast.PBodyParameterInfo) (methodSyntaxProduct,bool) {
    if p==nil{return methodSyntaxProduct{},false}
    ids:=make([]methodSyntaxProduct,0,p.ShareableParameters.Len())
    for _,id:=range p.ShareableParameters.Values(){v,ok:=methodIDUse(id);if !ok{return methodSyntaxProduct{},false};ids=append(ids,v)}
    return methodCase("PBodyParameterInfo",methodVector(ids)),true
}
func methodBlock(b *ast.PBlock) (methodSyntaxProduct,bool) {
    if b==nil{return methodSyntaxProduct{},false}
    statements:=make([]methodSyntaxProduct,0,b.Stmts.Len())
    for _,s:=range b.Stmts.Values(){
        switch stmt:=s.(type){
        case *ast.PEmptyStmt:
            if stmt==nil{return methodSyntaxProduct{},false};statements=append(statements,methodCase("PEmptyStmt"))
        case *ast.PReturn:
            if stmt==nil{return methodSyntaxProduct{},false}
            es,ok:=methodExpressions(stmt.Exps.Values());if !ok{return methodSyntaxProduct{},false}
            statements=append(statements,methodCase("PReturn",es))
        default:return methodSyntaxProduct{},false
        }
    }
    return methodCase("PBlock",methodVector(statements)),true
}
func methodBody(opt ast.SourceAstOption[*ast.SourceBodyPair]) (methodSyntaxProduct,bool) {
    if opt.IsEmpty(){return methodCase("None"),true}
    params,ok:=methodBodyParameterInfo(opt.Get().First());if !ok{return methodSyntaxProduct{},false}
    block,ok:=methodBlock(opt.Get().Second());if !ok{return methodSyntaxProduct{},false}
    return methodCase("Some",methodCase("Tuple2",params,block)),true
}
func methodDeclaration(d *ast.PMethodDecl) (methodSyntaxProduct,bool) {
    if d==nil||d.Result==nil{return methodSyntaxProduct{},false}
    id,ok:=methodIDDef(d.Id);if !ok{return methodSyntaxProduct{},false}
    receiver,ok:=methodReceiver(d.Receiver);if !ok{return methodSyntaxProduct{},false}
    args,ok:=methodParameters(d.Args.Values());if !ok{return methodSyntaxProduct{},false}
    outs,ok:=methodParameters(d.Result.Outs.Values());if !ok{return methodSyntaxProduct{},false}
    spec,ok:=methodSpec(d.Spec);if !ok{return methodSyntaxProduct{},false}
    body,ok:=methodBody(d.Body);if !ok{return methodSyntaxProduct{},false}
    return methodCase("PMethodDecl",id,receiver,args,methodCase("PResult",outs),spec,body),true
}
func mpredicateDeclaration(d *ast.PMPredicateDecl) (methodSyntaxProduct,bool) {
    if d==nil{return methodSyntaxProduct{},false}
    id,ok:=methodIDDef(d.Id);if !ok{return methodSyntaxProduct{},false}
    receiver,ok:=methodReceiver(d.Receiver);if !ok{return methodSyntaxProduct{},false}
    args,ok:=methodParameters(d.Args.Values());if !ok{return methodSyntaxProduct{},false}
    body,ok:=methodSourceExprOption(d.Body);if !ok{return methodSyntaxProduct{},false}
    return methodCase("PMPredicateDecl",id,receiver,args,body),true
}
// Interface signature products use the actual syntax constructor fields.
// Do not force MethodSpec.ItfType or resolve any embedded name: both are
// separate source operations, not case-class fields. Nested anonymous
// interface types and other unsupported parameter/spec syntax refuse via
// the existing admitted methodType/methodSpec descriptors.
func methodSignature(d *ast.PMethodSig) (methodSyntaxProduct,bool) {
    if d==nil||d.Result==nil{return methodSyntaxProduct{},false}
    id,ok:=methodIDDef(d.Id);if !ok{return methodSyntaxProduct{},false}
    args,ok:=methodParameters(d.Args.Values());if !ok{return methodSyntaxProduct{},false}
    outs,ok:=methodParameters(d.Result.Outs.Values());if !ok{return methodSyntaxProduct{},false}
    spec,ok:=methodSpec(d.Spec);if !ok{return methodSyntaxProduct{},false}
    return methodCase("PMethodSig",id,args,methodCase("PResult",outs),spec,methodBool(d.IsGhost)),true
}
func mpredicateSignature(d *ast.PMPredicateSig) (methodSyntaxProduct,bool) {
    if d==nil{return methodSyntaxProduct{},false}
    id,ok:=methodIDDef(d.Id);if !ok{return methodSyntaxProduct{},false}
    args,ok:=methodParameters(d.Args.Values());if !ok{return methodSyntaxProduct{},false}
    return methodCase("PMPredicateSig",id,args),true
}
func methodInterfaceDeclaration(d *ast.PInterfaceType) (methodSyntaxProduct,bool) {
    if d==nil{return methodSyntaxProduct{},false}
    embedded:=make([]methodSyntaxProduct,0,d.Embedded.Len())
    for _,entry:=range d.Embedded.Values() {
        if entry==nil{return methodSyntaxProduct{},false}
        // PInterfaceName contains a PTypeName, not a semantic InterfaceT.
        name,ok:=scalaReceiverDescribeName(entry.Typ);if !ok{return methodSyntaxProduct{},false}
        embedded=append(embedded,methodCase("PInterfaceName",methodSyntaxProduct{tag:"$syntax",syntax:name}))
    }
    methods:=make([]methodSyntaxProduct,0,d.MethSpecs.Len())
    for _,entry:=range d.MethSpecs.Values() {
        spec,ok:=methodSignature(entry);if !ok{return methodSyntaxProduct{},false}
        methods=append(methods,spec)
    }
    predicates:=make([]methodSyntaxProduct,0,d.PredSpecs.Len())
    for _,entry:=range d.PredSpecs.Values() {
        spec,ok:=mpredicateSignature(entry);if !ok{return methodSyntaxProduct{},false}
        predicates=append(predicates,spec)
    }
    return methodCase("PInterfaceType",methodVector(embedded),methodVector(methods),methodVector(predicates)),true
}

// Retain actual constructor products rather than reconstructing an
// eagerly restricted methodSyntaxProduct. SymbolTable.scala:204,214,
// 272,277,343,347. Syntax fields are the actual immutable source AST
// constructor objects. Shared frontend equality/hash laws are invoked
// only on the source collection operation demanding them.
type scalaMethodMemberProduct struct {
    class string
    declaration ast.PNode
    interfaceDeclaration *ast.PInterfaceType
    ghost bool
    owner *TypeInfoImpl
    builtinTag string
}

func scalaMethodBuiltinProduct(tag st.BuiltInMemberTag,rep ast.PNode,owner *TypeInfoImpl,method bool)(scalaMethodMemberProduct,bool){
    class,_,isMethod,ok:=st.ReceiverBuiltinTagProduct(tag)
    if !ok||isMethod!=method||owner==nil||owner.tree==nil{return scalaMethodMemberProduct{},false}
    p,ok:=rep.(*ast.PPackage)
    // Actual MemberResolution built-in vectors retain the owner's tree.root.
    // Never substitute a built-in package, structural name or other owner.
    if !ok||p==nil||owner.tree.Root()!=p{return scalaMethodMemberProduct{},false}
    if method{return scalaMethodMemberProduct{class:"BuiltInMethod",declaration:p,owner:owner,builtinTag:class},true}
    return scalaMethodMemberProduct{class:"BuiltInMPredicate",declaration:p,owner:owner,builtinTag:class},true
}

func scalaMethodMemberDescribe(m st.TypeMember) (scalaMethodMemberProduct,bool) {
    var out scalaMethodMemberProduct
    switch member:=m.(type){
    case *st.MethodImpl:
        if member==nil||member.Decl==nil{return out,false}
        owner,ok:=scalaReceiverOwnerIdentity(member.Context());if !ok{return out,false}
        return scalaMethodMemberProduct{class:"MethodImpl",declaration:member.Decl,ghost:member.Ghost(),owner:owner},true
    case *st.MPredicateImpl:
        if member==nil||member.Decl==nil{return out,false}
        owner,ok:=scalaReceiverOwnerIdentity(member.Context());if !ok{return out,false}
        return scalaMethodMemberProduct{class:"MPredicateImpl",declaration:member.Decl,owner:owner},true
    case *st.MethodSpec:
        if member==nil||member.Spec==nil||member.ItfDef==nil{return out,false}
        owner,ok:=scalaReceiverOwnerIdentity(member.Context());if !ok{return out,false}
        return scalaMethodMemberProduct{class:"MethodSpec",declaration:member.Spec,interfaceDeclaration:member.ItfDef,ghost:member.Ghost(),owner:owner},true
    case *st.MPredicateSpec:
        if member==nil||member.Decl==nil||member.ItfDef==nil{return out,false}
        owner,ok:=scalaReceiverOwnerIdentity(member.Context());if !ok{return out,false}
        return scalaMethodMemberProduct{class:"MPredicateSpec",declaration:member.Decl,interfaceDeclaration:member.ItfDef,owner:owner},true
    case *st.BuiltInMethod:
        if member==nil{return out,false}
        owner,ok:=scalaReceiverOwnerIdentity(member.Context());if !ok{return out,false}
        return scalaMethodBuiltinProduct(member.Tag(),member.Rep(),owner,true)
    case *st.BuiltInMPredicate:
        if member==nil{return out,false}
        owner,ok:=scalaReceiverOwnerIdentity(member.Context());if !ok{return out,false}
        return scalaMethodBuiltinProduct(member.Tag(),member.Rep(),owner,false)
    default:return out,false
    }
}

// Source generated case-class equals checks actual receiver reference,
// concrete class, primitive ghost before the reference fields, then
// declaration order. MPredicate variants inherit ghostness but it is
// not a constructor field. Built-in tag is an actual named case object;
// its package field is the real retained PPackage, not a limited syntax
// descriptor. Unknown nested equality remains a technical unknown.
func scalaMethodMemberEqual(left,right st.TypeMember) (bool,bool) {
    l,lok:=scalaMethodMemberDescribe(left);r,rok:=scalaMethodMemberDescribe(right)
    if !lok||!rok{return false,false}
    if left==right{return true,true}
    if l.class!=r.class{return false,true}
    if l.class=="MethodImpl"||l.class=="MethodSpec"{
        if l.ghost!=r.ghost{return false,true}
    }
    if l.builtinTag!=r.builtinTag{return false,true}
    equal,known:=ast.ScopedAstExactProductEqual(l.declaration,r.declaration)
    if !known||!equal{return equal,known}
    if l.interfaceDeclaration!=nil{
        equal,known=ast.ScopedAstExactProductEqual(l.interfaceDeclaration,r.interfaceDeclaration)
        if !known||!equal{return equal,known}
    }
    return l.owner==r.owner,true
}

func scalaMethodMemberHash(member st.TypeMember) (uint32,bool) {
    m,ok:=scalaMethodMemberDescribe(member);if !ok{return 0,false}
    // This domain uses the existing process-wide legal source Object hash
    // seed. It is allocated only when the original hash is demanded,
    // and introduces no independent AST identity or numeric JVM claim.
    domain:=ast.NewSourceNameManagerKeyHashDomain()
    var fields []uint32
    if m.builtinTag!=""{
        tag,ok:=util.ScalaCaseClassValueHash(m.builtinTag);if !ok{return 0,false}
        fields=append(fields,tag)
    }
    declaration,ok:=domain.Hash(m.declaration);if !ok{return 0,false}
    fields=append(fields,declaration)
    if m.interfaceDeclaration!=nil{
        itf,ok:=domain.Hash(m.interfaceDeclaration);if !ok{return 0,false}
        fields=append(fields,itf)
    }
    if m.class=="MethodImpl"||m.class=="MethodSpec"{
        ghost:=uint32(1237);if m.ghost{ghost=1231}
        fields=append(fields,ghost)
    }
    owner,ok:=scalaReceiverOwnerIdentityHash(m.owner);if !ok{return 0,false}
    fields=append(fields,owner)
    return util.ScalaCaseClassValueHash(m.class,fields...)
}
