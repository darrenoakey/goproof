// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual DefaultPredicateEncoding.scala27–75 source Writer and body Option.
package defaults
import(
    in "gobra-direct/ast/ast_internal"
    frontend "gobra-direct/ast/frontend"
    "gobra-direct/translator/encodings/combinators"
    "gobra-direct/translator/util"
    "gobra-direct/viper/deps/sourcewritervec"
    vpr "gobra-direct/viper/silver"
)
// ViperUtil.scala29–35 selected fitting Vector headOption, tail,
// then foldLeft. The caller already completed the actual ++ regions.
func sourcePredicateBigAnd(v in.SourceDesugarResultVector[vpr.Exp],pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)vpr.Exp{
    var head frontend.SourceAstOption[vpr.Exp]
    if v.Len()==0{head=frontend.NewSourceAstNone[vpr.Exp]()}else{head=frontend.NewSourceAstSome(v.At(0))}
    if head.IsEmpty(){return vpr.NewTrueLit(pos,info,errT)}
    tail,known:=sourcewritervec.Tail(v.SourceEffects());if !known{panic(sourcePureEncodingUnavailable{})}
    result:=head.Get()
    for i:=0;i<tail.Len();i++{result=vpr.NewAnd(result,tail.At(i),pos,info,errT)}
    return result
}
func sourcePredicateAppend(v in.SourceDesugarResultVector[vpr.Exp],x vpr.Exp)in.SourceDesugarResultVector[vpr.Exp]{
    singleton:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{x})
    return sourcePureConcat(v,singleton)
}
func sourceEncodePredicate(src in.Member,name func()string,receiver func()*in.ParameterIn,f in.SourcePredicateMemberFields,encCtx combinators.Context)util.MemberWriter[*vpr.Predicate]{
    ctx:=fullContext(encCtx)
    pos,info,errT:=metaOf(src)
    var vRecv *vpr.LocalVarDecl
    var vRecvPres util.MemberWriter[in.SourceDesugarResultVector[vpr.Exp]]
    if receiver!=nil{
        vRecv=ctx.Variable(receiver())
        // The original receiver lift/Option.toVector and sequence
        // completes before the independent argument vector map.
        vRecvPres=util.ScopedSourceSequenceWriters(sourcePureReceiverCondition(receiver(),ctx))
    }
    vArgs:=sourcePureVariableMap(f.Args,ctx)
    vArgPres:=util.ScopedSourceSequenceWriters(sourcePureConditions(f.Args,ctx.VarPrecondition))
    var mappedBody frontend.SourceAstOption[util.MemberWriter[vpr.Exp]]
    if f.Body.IsEmpty(){mappedBody=frontend.NewSourceAstNone[util.MemberWriter[vpr.Exp]]()}else{
        // The original Option.map captures b once before the writer body.
        b:=f.Body.Get()
        var w util.MemberWriter[vpr.Exp]
        if receiver!=nil{
            w=util.FlatMap(vRecvPres,func(rwc in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[vpr.Exp]{
                return util.FlatMap(vArgPres,func(awc in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[vpr.Exp]{
                    return util.Map(ctx.Postcondition(b),func(vBody vpr.Exp)vpr.Exp{
                        return sourcePredicateBigAnd(sourcePredicateAppend(sourcePureConcat(rwc,awc),vBody),pos,info,errT)
                    })
                })
            })
        }else{
            w=util.FlatMap(vArgPres,func(wc in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[vpr.Exp]{
                return util.Map(ctx.Postcondition(b),func(vBody vpr.Exp)vpr.Exp{
                    return sourcePredicateBigAnd(sourcePredicateAppend(wc,vBody),pos,info,errT)
                })
            })
        }
        mappedBody=frontend.NewSourceAstSome(w)
    }
    // ViperWriter.option: None unit or map actual Some writer result.
    var body util.MemberWriter[frontend.SourceAstOption[vpr.Exp]]
    if mappedBody.IsEmpty(){body=util.UnitWriter[util.MemberKind](frontend.NewSourceAstNone[vpr.Exp]())}else{
        body=util.Map(mappedBody.Get(),frontend.NewSourceAstSome[vpr.Exp])
    }
    type binding struct{body frontend.SourceAstOption[vpr.Exp];predicate *vpr.Predicate}
    mapped:=util.Map(body,func(vBody frontend.SourceAstOption[vpr.Exp])*binding{
        // Original name before receiver +: argument Vector, then body.
        n:=name()
        args:=vArgs
        if receiver!=nil{
            values:=make([]*vpr.LocalVarDecl,vArgs.Len()+1)
            values[0]=vRecv
            for i:=1;i<len(values);i++{values[i]=vArgs.At(i-1)}
            lower,known:=sourcewritervec.BuildFrom(vArgs.SourceEffects(),values);if !known{panic(sourcePureEncodingUnavailable{})}
            args=in.NewSourceDesugarResultVectorFromEffects(lower)
        }
        result,known:=vpr.ScopedSourceNewPredicate(n,vpr.ScopedSourcePredicateFields{Args:args.SourceEffects(),Body:vBody.LowerSourceOption()},pos,info,errT)
        if !known{panic(sourcePureEncodingUnavailable{})}
        return &binding{vBody,result}
    })
    return util.Map(mapped,func(b *binding)*vpr.Predicate{return b.predicate})
}
