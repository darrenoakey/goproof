// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Desugar.scala2217–2250,2320–2363 and internal Program.scala
// pure function/method/domain call first-list args Vector.
package internal

import "gobra-direct/reporting"

func NewSourcePureFunctionCall(f *FunctionProxy,args SourceDesugarResultVector[Expr],typ Type,reveal bool,info reporting.ParserInfo)*PureFunctionCall{
    x:=NewPureFunctionCall(f,args.Values(),typ,reveal,info)
    x.sourceCallArgs=&sourceLiteralExprVectorOwner{self:x,vector:args}
    return x
}
func NewSourcePureMethodCall(recv Expr,m *MethodProxy,args SourceDesugarResultVector[Expr],typ Type,reveal bool,info reporting.ParserInfo)*PureMethodCall{
    x:=NewPureMethodCall(recv,m,args.Values(),typ,reveal,info)
    x.sourceCallArgs=&sourceLiteralExprVectorOwner{self:x,vector:args}
    return x
}
func NewSourceDomainFunctionCall(f *DomainFuncProxy,args SourceDesugarResultVector[Expr],typ Type,info reporting.ParserInfo)*DomainFunctionCall{
    x:=NewDomainFunctionCall(f,args.Values(),typ,info)
    x.sourceCallArgs=&sourceLiteralExprVectorOwner{self:x,vector:args}
    return x
}
func(x *PureFunctionCall)ScopedSourceCallArgsMarked()bool{return x!=nil&&x.sourceCallArgs!=nil}
func(x *PureMethodCall)ScopedSourceCallArgsMarked()bool{return x!=nil&&x.sourceCallArgs!=nil}
func(x *DomainFunctionCall)ScopedSourceCallArgsMarked()bool{return x!=nil&&x.sourceCallArgs!=nil}
func(x *PureFunctionCall)ScopedSourceCallArgs()(SourceDesugarResultVector[Expr],bool){
    if x==nil{return SourceDesugarResultVector[Expr]{},false}
    return sourceLiteralExprVector(x.sourceCallArgs,x,x.Args)
}
func(x *PureMethodCall)ScopedSourceCallArgs()(SourceDesugarResultVector[Expr],bool){
    if x==nil{return SourceDesugarResultVector[Expr]{},false}
    return sourceLiteralExprVector(x.sourceCallArgs,x,x.Args)
}
func(x *DomainFunctionCall)ScopedSourceCallArgs()(SourceDesugarResultVector[Expr],bool){
    if x==nil{return SourceDesugarResultVector[Expr]{},false}
    return sourceLiteralExprVector(x.sourceCallArgs,x,x.Args)
}
