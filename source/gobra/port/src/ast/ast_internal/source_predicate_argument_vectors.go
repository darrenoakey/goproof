// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Actual Program.scala FPredicateAccess/MPredicateAccess first-list
// converted source argument Vector from Desugar.scala5020–5063.
package internal
import "gobra-direct/reporting"

func NewSourceFPredicateAccess(pred *FPredicateProxy,args SourceDesugarResultVector[Expr],info reporting.ParserInfo)*FPredicateAccess{
    x:=NewFPredicateAccess(pred,args.Values(),info)
    x.sourcePredicateArgs=&sourceLiteralExprVectorOwner{self:x,vector:args}
    return x
}
func NewSourceMPredicateAccess(recv Expr,pred *MPredicateProxy,args SourceDesugarResultVector[Expr],info reporting.ParserInfo)*MPredicateAccess{
    x:=NewMPredicateAccess(recv,pred,args.Values(),info)
    x.sourcePredicateArgs=&sourceLiteralExprVectorOwner{self:x,vector:args}
    return x
}
func(x *FPredicateAccess)ScopedSourcePredicateArgsMarked()bool{return x!=nil&&x.sourcePredicateArgs!=nil}
func(x *MPredicateAccess)ScopedSourcePredicateArgsMarked()bool{return x!=nil&&x.sourcePredicateArgs!=nil}
func(x *FPredicateAccess)ScopedSourcePredicateArgs()(SourceDesugarResultVector[Expr],bool){
    if x==nil{return SourceDesugarResultVector[Expr]{},false}
    return sourceLiteralExprVector(x.sourcePredicateArgs,x,x.Args)
}
func(x *MPredicateAccess)ScopedSourcePredicateArgs()(SourceDesugarResultVector[Expr],bool){
    if x==nil{return SourceDesugarResultVector[Expr]{},false}
    return sourceLiteralExprVector(x.sourcePredicateArgs,x,x.Args)
}
