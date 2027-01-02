// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected DefaultPureMethodEncoding.scala31–116 source
// Vector/Option/Writer chronology. Result-variable strategy and
// annotation/Silver Function publication remain separate source gates.
package defaults

import(
    in "gobra-direct/ast/ast_internal"
    frontend "gobra-direct/ast/frontend"
    "gobra-direct/translator/context"
    "gobra-direct/translator/encodings/combinators"
    "gobra-direct/translator/util"
    "gobra-direct/util/scalasilver"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)

type sourcePureEncodingUnavailable struct{}
func(sourcePureEncodingUnavailable)Error()string{return "actual source pure member encoding unavailable"}

func sourcePureMap[A,B any](v in.SourceDesugarResultVector[A],f func(A)B)in.SourceDesugarResultVector[B]{
    mapped,known:=sourcewritervec.Map(v.SourceEffects(),func(a A)(B,bool){return f(a),true})
    if !known{panic(sourcePureEncodingUnavailable{})}
    return in.NewSourceDesugarResultVectorFromEffects(mapped)
}
func sourcePureConcat[A any](a,b in.SourceDesugarResultVector[A])in.SourceDesugarResultVector[A]{
    v,known:=sourcewritervec.Concat(a.SourceEffects(),b.SourceEffects())
    if !known{panic(sourcePureEncodingUnavailable{})}
    return in.NewSourceDesugarResultVectorFromEffects(v)
}
func sourcePureVariableMap[A in.BodyVar](vars in.SourceDesugarResultVector[A],ctx context.Context)in.SourceDesugarResultVector[*vpr.LocalVarDecl]{
    return sourcePureMap(vars,func(v A)*vpr.LocalVarDecl{return ctx.Variable(v)})
}
func sourcePureLiftWriter(w util.MemberWriter[vpr.Exp],present bool)frontend.SourceAstOption[util.MemberWriter[vpr.Exp]]{
    // Actual Context lift result factory at its selected caller. The
    // PF call has already completed; no second guard or callback.
    if present{return frontend.NewSourceAstSome(w)}
    return frontend.NewSourceAstNone[util.MemberWriter[vpr.Exp]]()
}
func sourcePureConditions[A any](vars in.SourceDesugarResultVector[A],f func(A)(util.MemberWriter[vpr.Exp],bool))in.SourceDesugarResultVector[util.MemberWriter[vpr.Exp]]{
    var out []util.MemberWriter[vpr.Exp]
    for i:=0;i<vars.Len();i++{
        opt:=sourcePureLiftWriter(f(vars.At(i)))
        if opt.IsDefined(){out=append(out,opt.Get())}
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func sourcePureReceiverCondition(recv *in.ParameterIn,ctx context.Context)in.SourceDesugarResultVector[util.MemberWriter[vpr.Exp]]{
    o:=sourcePureLiftWriter(ctx.VarPrecondition(recv))
    if o.IsEmpty(){return in.NewSourceDesugarResultVectorFromMappedResult[util.MemberWriter[vpr.Exp]](nil)}
    return in.NewSourceDesugarResultVectorFromMappedResult([]util.MemberWriter[vpr.Exp]{o.Get()})
}

func sourceEncodePureFunction(src in.Member,name func()string,receiver func()*in.ParameterIn,f in.SourcePureMemberFields,isOpaque bool,encCtx combinators.Context)util.MemberWriter[*vpr.Function]{
    rt.Require(f.Results.Len()==1,nil)
    ctx:=fullContext(encCtx)
    pos,info,errT:=metaOf(src)
    infoWithOpaque:=util.ScopedSourceMaybeAttachOpaque(info,isOpaque)
    var vRecv *vpr.LocalVarDecl
    var vRecvPres in.SourceDesugarResultVector[util.MemberWriter[vpr.Exp]]
    if receiver!=nil{
        vRecv=ctx.Variable(receiver())
        vRecvPres=sourcePureReceiverCondition(receiver(),ctx)
    }
    vArgs:=sourcePureVariableMap(f.Args,ctx)
    vArgPres:=sourcePureConditions(f.Args,ctx.VarPrecondition)
    vResults:=sourcePureVariableMap(f.Results,ctx)
    vResultPosts:=sourcePureConditions(f.Results,ctx.VarPostcondition)
    rt.Assert(vResults.Len()==1,nil)
    resultType:=vResults.At(0).Typ()

    // Per-post actual outer metadata capture, then the original
    // selected Innermost name rule, no native strategy fallback.
    fixResultvar:=func(x vpr.Exp)vpr.Exp{
        pos,info,errT:=x.Pos(),x.Info(),x.ErrT()
        result,known:=scalasilver.SourcePureResultvar(x,func()string{return f.Results.At(0).Id},resultType,pos,info,errT)
        if !known{panic(sourcePureEncodingUnavailable{})}
        return result
    }
    // For a method, recv pre ++ arg pre completes before mapping
    // original pres. A function has no synthetic receiver Vector.
    preWriters:=vArgPres
    if receiver!=nil{preWriters=sourcePureConcat(vRecvPres,vArgPres)}
    pres:=sourcePureConcat(preWriters,sourcePureMap(f.Pres,ctx.Precondition))
    return util.FlatMap(util.ScopedSourceSequenceWriters(pres),func(encodedPres in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[*vpr.Function]{
        posts:=sourcePureConcat(vResultPosts,sourcePureMap(f.Posts,func(a in.Assertion)util.MemberWriter[vpr.Exp]{return util.Map(ctx.Postcondition(a),fixResultvar)}))
        return util.FlatMap(util.ScopedSourceSequenceWriters(posts),func(encodedPosts in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[*vpr.Function]{
            measures:=sourcePureMap(f.Termination,func(m in.TerminationMeasure)util.MemberWriter[vpr.Exp]{return util.MemberPure(ctx.Assertion(m))})
            return util.FlatMap(util.ScopedSourceSequenceWriters(measures),func(encodedMeasures in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[*vpr.Function]{
                // Actual body.map produces a distinct Some(writer);
                // option then maps the writer result into Some(exp).
                var mappedBody frontend.SourceAstOption[util.MemberWriter[vpr.Exp]]
                if f.Body.IsEmpty(){mappedBody=frontend.NewSourceAstNone[util.MemberWriter[vpr.Exp]]()}else{
                    writer:=util.MemberPure(util.Map(ctx.Expression(f.Body.Get()),func(x vpr.Exp)vpr.Exp{return x}))
                    mappedBody=frontend.NewSourceAstSome(writer)
                }
                var body util.MemberWriter[frontend.SourceAstOption[vpr.Exp]]
                if mappedBody.IsEmpty(){body=util.UnitWriter[util.MemberKind](frontend.NewSourceAstNone[vpr.Exp]())}else{
                    body=util.Map(mappedBody.Get(),frontend.NewSourceAstSome[vpr.Exp])
                }
                type binding struct{body frontend.SourceAstOption[vpr.Exp];annotated vpr.Info;function *vpr.Function}
                mapped:=util.Map(body,func(encodedBody frontend.SourceAstOption[vpr.Exp]) *binding{
                    // Actual recursive annotation vector/Map1/ConsInfo
                    // source value binding before the final constructor.
                    annotated,known:=util.ScopedSourceAttachAnnotationVector(f.Annotations.SourceEffects(),infoWithOpaque)
                    if !known{panic(sourcePureEncodingUnavailable{})}
                    functionName:=name()
                    formalArgs:=vArgs
                    if receiver!=nil{
                        values:=make([]*vpr.LocalVarDecl,vArgs.Len()+1)
                        values[0]=vRecv
                        for i:=1;i<len(values);i++{values[i]=vArgs.At(i-1)}
                        formalArgs=in.NewSourceDesugarResultVectorFromMappedResult(values)
                    }
                    allPres:=sourcePureConcat(encodedPres,encodedMeasures)
                    function,known:=vpr.ScopedSourceNewPureFunction(functionName,resultType,vpr.ScopedSourcePureFunctionFields{
                        Args:formalArgs.SourceEffects(),Pres:allPres.SourceEffects(),Posts:encodedPosts.SourceEffects(),Body:encodedBody.LowerSourceOption(),
                    },pos,annotated,errT)
                    if !known{panic(sourcePureEncodingUnavailable{})}
                    return &binding{encodedBody,annotated,function}
                })
                return util.Map(mapped,func(b *binding)*vpr.Function{return b.function})
            })
        })
    })
}
