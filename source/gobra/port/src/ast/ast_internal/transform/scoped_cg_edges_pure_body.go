// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned CGEdgesTerminationTransform.scala:181–233.
// Actual selected pure-method body and change producer, source table only.
// The outer source method dispatch/guard is not activated here.
package transform

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/sourcebase/scalasorted"
    "gobra-direct/translator/names"
    "gobra-direct/util"
)

// Caller has already selected the exact nonempty-termination original
// source PureMethod guard. Source result assertion precedes Info/fallback
// construction. The native Expr argument slices are structural projections
// of the original covariant Vector[Parameter.In] (occurrence identity
// remains separately unbound).
func scopedCGEdgesPureBody(c scopedCGEdgesChanges,table *in.LookupTable,
    m *in.PureMethod,proxy *in.MethodProxy,implementations scalasorted.Set[in.Type],
)(scopedCGEdgesChanges,bool){
    if _,selected:=table.ScopedSourceFields();!selected{return scopedCGEdgesChanges{},false}
    if m==nil||proxy==nil{return scopedCGEdgesChanges{},false}

    util.ViolationCondition(len(m.Results)==1,func()string{return "Expected one and only one out-parameter."})
    src:=m.Info
    fallbackProxy:=names.InterfaceMethodCopy(m.Name,"fallback")
    fallbackTermMeasures:=[]in.TerminationMeasure{in.NewNonItfMethodWildcardMeasure(in.ExprOpt{},src)}
    fallbackFunction:=in.NewPureMethod(m.Receiver,fallbackProxy,m.Args,m.Results,m.Pres,m.Posts,fallbackTermMeasures,m.BackendAnnotations,in.ExprOpt{},m.IsOpaque,src)

    returnType:=m.Results[0].GetTyp()
    fallbackProxyCall:=in.NewPureMethodCall(m.Receiver,fallbackProxy,exprsOfParams(m.Args),returnType,false,src)

    // Original implementations.toVector.flatMap(impl =>
    // table.lookup(impl, proxy.name).map(implProxy => (impl,implProxy))).
    // Complete EVERY lookup before the first foldLeft body executes.
    values,known:=implementations.Elements()
    if !known{return scopedCGEdgesChanges{},false}
    var pairs []implPair
    for _,impl:=range values{
        if p,found:=table.LookupMember(impl,proxy.Name);found{
            pairs=append(pairs,implPair{subT:impl,member:p})
        }
    }

    var accum in.Expr=fallbackProxyCall
    for _,pair:=range pairs{
        implProxy,ok:=pair.member.(*in.MethodProxy)
        if !ok||implProxy==nil{
            // Source unexpected proxy diagnostic rendering not admitted.
            return scopedCGEdgesChanges{},false
        }
        if _,isInterface:=pair.subT.(*in.InterfaceT);!isInterface{
            // Source first condition argument is evaluated before the
            // true-branch call and its distinct TypeAssertion constructor.
            typeOf:=in.NewTypeOf(m.Receiver,src)
            expr,known:=scopedCGEdgesTypeAsExpr(pair.subT,src)
            if !known{return scopedCGEdgesChanges{},false}
            cond:=in.NewEqCmp(typeOf,expr,src)
            call:=in.NewPureMethodCall(in.NewTypeAssertion(m.Receiver,pair.subT,src),implProxy,exprsOfParams(m.Args),returnType,false,src)
            accum=in.NewConditional(cond,call,accum,returnType,src)
        }else{
            same,known:=in.ScopedSourceInternalProxyEqual(implProxy,proxy)
            if !known||!same{
                // Exact source redeclaration diagnostic rendering unbound;
                // do not silently treat an unproven method as embedded.
                return scopedCGEdgesChanges{},false
            }
            // Embedded source method retains the original accumulator.
        }
    }
    terminationCheckBody:=in.NewConditional(in.NewBoolLit(true,src),fallbackProxyCall,accum,returnType,src)
    transformed:=in.NewPureMethod(m.Receiver,m.Name,m.Args,m.Results,m.Pres,m.Posts,m.TerminationMeasures,m.BackendAnnotations,in.ExprOpt{Value:terminationCheckBody,Defined:true},m.IsOpaque,src)
    return c.pure(m,transformed,fallbackFunction,proxy,fallbackProxy)
}
