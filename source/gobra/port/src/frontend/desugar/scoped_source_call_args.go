// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected functionCallDAux and functionCallArgsD,
// Desugar.scala2256–2268 and 2435–2450.
package desugar

import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info"
    "gobra-direct/theory"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
    "gobra-direct/util"
)

// Actual fsym.args val retains the source Vector from its declaration.
// Only the concrete function/method/domain call owner is admitted.
func sourceCallSymbolArgs(f st.WithArguments)ast.SourceParameterVector{
    switch x:=f.(type){
    case *st.Function:return x.ScopedSourceArgsVector()
    case *st.Closure:return x.ScopedSourceArgsVector()
    case *st.MethodImpl:return x.ScopedSourceArgsVector()
    case *st.MethodSpec:return x.ScopedSourceArgsVector()
    case *st.DomainFunction:return x.ScopedSourceArgsVector()
    case *st.FPredicate:return x.ScopedSourceArgsVector()
    case *st.MPredicateImpl:return x.ScopedSourceArgsVector()
    case *st.MPredicateSpec:return x.ScopedSourceArgsVector()
    default:panic(scopedLoweringAttributionUnavailable{stage:"actual function-call symbol argument Vector"})
    }
}
func(d *desugarer)sourceCallParameterTypes(f st.WithArguments)st.ScopedSourceFrontendTypeVector{
    params:=sourceCallSymbolArgs(f)
    return st.ScopedSourceMapParameterTypes(params,func(p ast.PParameter)st.Type{
        return d.loweringMiscType(contextInfo(f.Context()),p)
    })
}

// Actual source params.length and params.lastOption/VariadicT extractor.
// The nonvariadic branch retains the actual selected writer result;
// tuple chaining/variadic packing remain explicitly unqualified.
func(d *desugarer)sourceFunctionCallArgsD(args ast.SourceInvokeArgsVector,params st.ScopedSourceFrontendTypeVector,ctx *functionContext,ti info.TypeInfo,src sourceMeta)w[sourceCallArgumentBinding]{
    count,known:=params.ScopedSourceSize();if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual function-call parameter type Vector"})}
    last:=ast.NewSourceAstNone[st.Type]()
    if count!=0{last=ast.NewSourceAstSome(params.ScopedSourceAt(count-1))}
    elem:=ast.NewSourceAstNone[st.Type]()
    if last.IsDefined(){
        if v,ok:=last.Get().(*st.VariadicT);ok{elem=ast.NewSourceAstSome(v.Elem())}
    }
    // Actual args.map(exprD) strict complete map before sequence runs.
    ws:=make([]w[in.Expr],args.Len())
    for i:=range ws{ws[i]=d.exprD(ctx,ti,args.At(i))}
    sequence:=sourceLiteralDSequence(sourceLiteralDVectorFromMap(ws))
    res:=mapW(sequence,func(v sourceLiteralDVector[in.Expr])sourceCallArgumentBinding{
        // Actual Vector(in.Tuple(targs)) extractor then count guard.
        // Tuple argument owner's source Vector remains held; only its
        // preexisting native result crosses the compatibility boundary.
        if v.source.Len()==1{
            if tuple,ok:=v.source.At(0).(*in.Tuple);ok{
                targs:=tuple.Args
                if count>1{return sourceCallArgumentBinding{native:targs}}
            }
        }
        return sourceCallArgumentBinding{source:v.source,known:true}
    })
    if elem.IsEmpty(){return res}
    // Actual Some branch consumes the completed original expression
    // sequence once. Packing's old native map/slice result is held.
    native:=mapW(res,func(a sourceCallArgumentBinding)[]in.Expr{return a.values()})
    return mapW(d.functionCallVariadicArgsD(native,args.Values(),count,func()st.Type{return elem.Get()},ti,src),func(values []in.Expr)sourceCallArgumentBinding{return sourceCallArgumentBinding{native:values}})
}

// Actual original argument result owner stays available through the
// selected call's next conversion. Native unknown tuple/variadic results
// cannot acquire a source occurrence by wrapping their projection.
type sourceCallArgumentBinding struct{
    source in.SourceDesugarResultVector[in.Expr]
    known bool
    native []in.Expr
}
func(a sourceCallArgumentBinding)values()[]in.Expr{
    if a.known{return a.source.Values()}
    return a.native
}
func(a sourceCallArgumentBinding)head()in.Expr{
    if a.known{
        if a.source.Len()==0{panic(rt.NewNoSuchElementException("empty.head"))}
        return a.source.At(0)
    }
    return a.native[0]
}
func(a sourceCallArgumentBinding)tail()sourceCallArgumentBinding{
    if a.known{
        tail,known:=sourcewritervec.Tail(a.source.SourceEffects())
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual method expression argument Vector.tail"})}
        return sourceCallArgumentBinding{source:in.NewSourceDesugarResultVectorFromEffects(tail),known:true}
    }
    return sourceCallArgumentBinding{native:a.native[1:]}
}
func(d *desugarer)sourceCallConversionParameterTypes(f st.WithArguments)st.ScopedSourceFrontendTypeVector{
    return st.ScopedSourceMapParameterTypes(sourceCallSymbolArgs(f),func(p ast.PParameter)st.Type{
        return d.loweringSymbType(contextInfo(f.Context()),p.GetType())
    })
}
// Original args zip params then arguments(Vector[Tuple2]) performs two
// separate strict maps: all typeD callbacks before any conversion.
func(d *desugarer)sourceConvertCallArguments(a sourceCallArgumentBinding,p st.ScopedSourceFrontendTypeVector)sourceCallArgumentBinding{
    if !a.known{panic(scopedLoweringAttributionUnavailable{stage:"actual call conversion input Vector"})}
    size,known:=p.ScopedSourceSize();if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual call conversion parameter Vector"})}
    type inputPair struct{from in.Expr;to st.Type}
    zipped:=make([]*inputPair,min(a.source.Len(),size))
    for i:=range zipped{zipped[i]=&inputPair{a.source.At(i),p.ScopedSourceAt(i)}}
    pairs:=sourceLiteralDVectorFromMap(zipped)
    type conversionPair struct{from in.Expr;to in.Type}
    intermediate:=make([]*conversionPair,pairs.source.Len())
    for i:=range intermediate{
        pair:=pairs.source.At(i)
        intermediate[i]=&conversionPair{pair.from,d.typeD(pair.to,theory.InParameter,pair.from.GetInfo())}
    }
    assignments:=sourceLiteralDVectorFromMap(intermediate)
    converted:=make([]in.Expr,assignments.source.Len())
    for i:=range converted{
        pair:=assignments.source.At(i)
        converted[i]=d.implicitConversion(pair.from.GetTyp(),pair.to,pair.from)
    }
    return sourceCallArgumentBinding{source:sourceLiteralDVectorFromMap(converted).source,known:true}
}
func(d *desugarer)sourceConvertFunctionCallArguments(a sourceCallArgumentBinding,f *st.FunctionT)sourceCallArgumentBinding{
    argCount:=a.source.Len()
    p,known:=f.ScopedSourceFunctionVector()
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual call conversion FunctionT argument Vector"})}
    size,known:=p.ScopedSourceSize()
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual call conversion FunctionT argument size"})}
    util.ViolationCondition(argCount==size,func()string{return "expected same number of arguments and types"})
    // Original guard and zip independently access ft.args.
    p,known=f.ScopedSourceFunctionVector()
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual call conversion repeated FunctionT argument Vector"})}
    return d.sourceConvertCallArguments(a,p)
}
