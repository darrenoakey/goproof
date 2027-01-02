// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Desugar.scala4990–5063 actual predicateCallAccD retained Vector
// receiver, conversion, proxy callbacks and concrete source constructor.
package desugar

import(
    in "gobra-direct/ast/ast_internal"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info"
    "gobra-direct/theory"
    "gobra-direct/util"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
func sourcePredicateTypes(a sourceCallArgumentBinding)[]in.Type{
    if !a.known{panic(scopedLoweringAttributionUnavailable{stage:"actual predicate converted argument Vector types"})}
    values:=make([]in.Type,a.source.Len())
    for i:=range values{values[i]=a.source.At(i).GetTyp()}
    return sourceLiteralDVectorFromMap(values).values()
}
func sourcePredicatePrepend(a sourceCallArgumentBinding,first in.Expr)sourceCallArgumentBinding{
    if !a.known||a.source.Len()>=32{panic(scopedLoweringAttributionUnavailable{stage:"actual predicate expression argument Vector prepend"})}
    values:=make([]in.Expr,a.source.Len()+1)
    values[0]=first
    copy(values[1:],a.source.Values())
    result,known:=sourcewritervec.BuildFrom(a.source.SourceEffects(),values)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual predicate expression argument Vector prepend"})}
    return sourceCallArgumentBinding{source:in.NewSourceDesugarResultVectorFromEffects(result),known:true}
}
func(d *desugarer)sourcePredicateCallAccD(ctx *functionContext,ti info.TypeInfo,p *ap.PredicateCall,src sourceMeta,getBuiltInPredType func(ap.BuiltInPredicateKind)*st.FunctionT)w[in.PredicateAccess]{
    convert:=func(args sourceCallArgumentBinding)sourceCallArgumentBinding{
        switch x:=p.Predicate.(type){
        case ap.BuiltInPredicateKind:
            return d.sourceConvertFunctionCallArguments(args,getBuiltInPredType(x))
        case ap.Symbolic:
            sym:=x.GetSymb()
            pred,ok:=sym.(st.Predicate)
            if !ok{util.Violation("expected a predicate symbol for a predicate call but got "+sym.String());return sourceCallArgumentBinding{}}
            return d.sourceConvertCallArguments(args,d.sourceCallConversionParameterTypes(pred))
        default:
            util.Violation("unexpected predicate kind, got "+p.Predicate.String())
            return sourceCallArgumentBinding{}
        }
    }
    args,known:=p.ScopedSourceArgs()
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual predicateCallAccD argument Vector"})}
    // Original strict pureExprD map, no expression Writer sequence here.
    values:=make([]in.Expr,args.Len())
    for i:=range values{values[i]=d.pureExprD(ctx,ti,args.At(i))}
    dArgs:=sourceCallArgumentBinding{source:sourceLiteralDVectorFromMap(values).source,known:true}
    switch x:=p.Predicate.(type){
    case *ap.Predicate:
        proxy:=d.fpredicateProxy(x.Id,ti)
        converted:=convert(dArgs)
        return unit[in.PredicateAccess](in.NewSourceFPredicateAccess(proxy,converted.source,src))
    case *ap.ReceivedPredicate:
        recv:=d.pureExprD(ctx,ti,x.Recv)
        withPath:=d.applyPatternMemberPathD(recv,x,x.Path,src)
        proxy:=d.mpredicateUseProxyD(x.Id,ti)
        converted:=convert(dArgs)
        return unit[in.PredicateAccess](in.NewSourceMPredicateAccess(withPath,proxy,converted.source,src))
    case *ap.PredicateExpr:
        withPath:=d.applyPatternMemberPathD(dArgs.head(),x,x.Path,src)
        proxy:=d.mpredicateUseProxyD(x.Id,ti)
        converted:=convert(dArgs.tail())
        return unit[in.PredicateAccess](in.NewSourceMPredicateAccess(withPath,proxy,converted.source,src))
    case *ap.PredExprInstance:
        util.Violation("this case should be handled somewhere else")
        return nil
    case *ap.ImplicitlyReceivedInterfacePredicate:
        proxy:=d.mpredicateUseProxyD(x.Id,ti)
        recvType:=d.typeD(x.Symb.ItfType(),theory.Receiver,src)
        recv:=d.implicitThisD(recvType,src)
        converted:=convert(dArgs)
        return unit[in.PredicateAccess](in.NewSourceMPredicateAccess(recv,proxy,converted.source,src))
    case *ap.BuiltInPredicate:
        // Original proxy argument first convertArgs/map(_.typ), then
        // independent second convertArgs for actual predicate access.
        tag:=rt.As[st.BuiltInFPredicateTag](x.Symb.Tag())
        proxy:=d.builtInFPredicateProxy(tag,sourcePredicateTypes(convert(dArgs)),src)
        converted:=convert(dArgs)
        return unit[in.PredicateAccess](in.NewSourceFPredicateAccess(proxy,converted.source,src))
    case *ap.BuiltInReceivedPredicate:
        recv:=d.pureExprD(ctx,ti,x.Recv)
        withPath:=d.applyPatternMemberPathD(recv,x,x.Path,src)
        converted:=convert(dArgs)
        proxy:=d.builtInMPredicateProxy(rt.As[st.BuiltInMPredicateTag](x.Symb.Tag()),withPath.GetTyp(),sourcePredicateTypes(converted),src)
        return unit[in.PredicateAccess](in.NewSourceMPredicateAccess(withPath,proxy,converted.source,src))
    case *ap.BuiltInPredicateExpr:
        withPath:=d.applyPatternMemberPathD(dArgs.head(),x,x.Path,src)
        converted:=convert(dArgs.tail())
        // Original independent second head, prepended to converted
        // receiver-free arguments before complete type map.
        argTypes:=sourcePredicateTypes(sourcePredicatePrepend(converted,dArgs.head()))
        proxy:=d.builtInMPredicateProxy(rt.As[st.BuiltInMPredicateTag](x.Symb.Tag()),withPath.GetTyp(),argTypes,src)
        return unit[in.PredicateAccess](in.NewSourceMPredicateAccess(withPath,proxy,converted.source,src))
    }
    util.Violation("unexpected predicate kind, got "+p.Predicate.String())
    return nil
}
