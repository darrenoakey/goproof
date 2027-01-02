// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source Gobra Program.scala937,961, and literal constructor products;
// Desugar.scala3244–3255,3275–3283. Actual selected mapped Writer
// result Vector is retained as a first-list field, never recreated from
// native slice. Generic collection backing remains held.
package internal

import(
    "reflect"
    "gobra-direct/reporting"
    "gobra-direct/util"
)

type sourceLiteralExprVectorOwner struct{
    self Node
    vector SourceDesugarResultVector[Expr]
}
func sourceLiteralExprRef(a,b Expr)bool{
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    return x.IsValid()&&y.IsValid()&&x.Type()==y.Type()&&x.Kind()==reflect.Pointer&&
        !x.IsNil()&&!y.IsNil()&&x.Pointer()==y.Pointer()
}
func sourceLiteralExprVector(o *sourceLiteralExprVectorOwner,self Node,native []Expr)(SourceDesugarResultVector[Expr],bool){
    if o==nil||o.self!=self||!o.vector.known(){return SourceDesugarResultVector[Expr]{},false}
    actual:=o.vector.retainedValues()
    if len(actual)!=len(native){return SourceDesugarResultVector[Expr]{},false}
    for i,x:=range actual{if !sourceLiteralExprRef(x,native[i]){return SourceDesugarResultVector[Expr]{},false}}
    return o.vector,true
}
func sourceLiteralExprProduct(o *sourceLiteralExprVectorOwner,self Node,native []Expr)(any,bool){
    if o==nil{return native,true}
    v,known:=sourceLiteralExprVector(o,self,native)
    if !known{return nil,false}
    return v,true
}
func sourceLiteralExprVectorEqual(a,b SourceDesugarResultVector[Expr])(bool,bool){
    same,known:=SourceDesugarResultVectorSame(a,b)
    if !known||same{return same,known}
    x,y:=a.retainedValues(),b.retainedValues()
    if len(x)!=len(y){return false,true}
    for i,e:=range x{
        equal,known:=ScopedCGExprEqual(e,y[i])
        if !known||!equal{return equal,known}
    }
    return true,true
}
func sourceLiteralExprVectorHash(v SourceDesugarResultVector[Expr])(uint32,bool){
    if !v.known(){return 0,false}
    hashes:=make([]uint32,0,v.Len())
    for _,e:=range v.retainedValues(){
        h,known:=ScopedCGExprHash(e);if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaVectorValueHash(hashes),true
}
func NewSourceSetLit(memberType Type,v SourceDesugarResultVector[Expr],info reporting.ParserInfo)*SetLit{
    p:=NewSetLit(memberType,v.Values(),info)
    p.sourceLiteralExprs=&sourceLiteralExprVectorOwner{self:p,vector:v}
    return p
}
func NewSourceMultisetLit(memberType Type,v SourceDesugarResultVector[Expr],info reporting.ParserInfo)*MultisetLit{
    p:=NewMultisetLit(memberType,v.Values(),info)
    p.sourceLiteralExprs=&sourceLiteralExprVectorOwner{self:p,vector:v}
    return p
}
func NewSourceStructLit(typ Type,v SourceDesugarResultVector[Expr],info reporting.ParserInfo)*StructLit{
    p:=NewStructLit(typ,v.Values(),info)
    p.sourceLiteralExprs=&sourceLiteralExprVectorOwner{self:p,vector:v}
    return p
}
func NewSourceAdtConstructorLit(typ Type,clause *AdtClauseProxy,v SourceDesugarResultVector[Expr],info reporting.ParserInfo)*AdtConstructorLit{
    p:=NewAdtConstructorLit(typ,clause,v.Values(),info)
    p.sourceLiteralExprs=&sourceLiteralExprVectorOwner{self:p,vector:v}
    return p
}
