// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected DefaultMethodEncoding.scala27–117 source parameter,
// initialization, spec/body Option and Writer sequence chronology.
// Body CodeLevel/MemberLevel wrappers and final Silver Method owner
// remain independently selected source dependencies.
package defaults

import(
    in "gobra-direct/ast/ast_internal"
    frontend "gobra-direct/ast/frontend"
    "gobra-direct/translator/encodings/combinators"
    "gobra-direct/translator/util"
    vpr "gobra-direct/viper/silver"
)
type sourceImpureEncodingUnavailable struct{}
func(sourceImpureEncodingUnavailable)Error()string{return "actual source impure member encoding unavailable"}

func sourceEncodeImpureMethod(src in.Member,name func()string,receiver func()*in.ParameterIn,f in.SourceImpureMemberFields,encCtx combinators.Context)util.MemberWriter[*vpr.Method]{
    pos,info,errT:=metaOf(src)
    ctx:=fullContext(encCtx)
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
    // Original results map initialization completely then cl.seqns,
    // before any pres generator, with actual retained source Vec.
    inits:=sourcePureMap(f.Results,func(r *in.ParameterOut)util.CodeWriter[vpr.Stmt]{return ctx.Initialization(r)})
    vResultInit:=util.ScopedSourceDefaultMethodInitSeqns(inits)
    preWriters:=vArgPres
    if receiver!=nil{preWriters=sourcePureConcat(vRecvPres,vArgPres)}
    pres:=sourcePureConcat(preWriters,sourcePureMap(f.Pres,ctx.Precondition))
    return util.FlatMap(util.ScopedSourceSequenceWriters(pres),func(encodedPres in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[*vpr.Method]{
        posts:=sourcePureConcat(vResultPosts,sourcePureMap(f.Posts,ctx.Postcondition))
        return util.FlatMap(util.ScopedSourceSequenceWriters(posts),func(encodedPosts in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[*vpr.Method]{
            terms:=sourcePureMap(f.Termination,func(m in.TerminationMeasure)util.MemberWriter[vpr.Exp]{return util.MemberPure(ctx.Assertion(m))})
            return util.FlatMap(util.ScopedSourceSequenceWriters(terms),func(encodedMeasures in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[*vpr.Method]{
                // Actual source body.map constructs Some(block writer),
                // then option maps the writer result into Some(Seqn).
                var mappedBody frontend.SourceAstOption[util.MemberWriter[*vpr.Seqn]]
                if f.Body.IsEmpty(){mappedBody=frontend.NewSourceAstNone[util.MemberWriter[*vpr.Seqn]]()}else{
                    b:=f.Body.Get()
                    block:=util.ScopedSourceOutlineMemberBlock(util.FlatMap(vResultInit,func(init *vpr.Seqn)util.CodeWriter[vpr.Stmt]{
                        return util.Map(ctx.Statement(b),func(core vpr.Stmt)vpr.Stmt{
                            // Original fresh Vector(init,core) and
                            // actual distinct vu.seqn source site.
                            stmts:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Stmt{init,core})
                            seqn,known:=vpr.ScopedSourceNewDefaultMethodBodySeqn(stmts.SourceEffects(),pos,info,errT)
                            if !known{panic(sourceImpureEncodingUnavailable{})}
                            return seqn
                        })
                    }))
                    mappedBody=frontend.NewSourceAstSome(block)
                }
                var body util.MemberWriter[frontend.SourceAstOption[*vpr.Seqn]]
                if mappedBody.IsEmpty(){body=util.UnitWriter[util.MemberKind](frontend.NewSourceAstNone[*vpr.Seqn]())}else{
                    body=util.Map(mappedBody.Get(),frontend.NewSourceAstSome[*vpr.Seqn])
                }
                type binding struct{body frontend.SourceAstOption[*vpr.Seqn];annotated vpr.Info;method *vpr.Method}
                mapped:=util.Map(body,func(encodedBody frontend.SourceAstOption[*vpr.Seqn])*binding{
                    annotated,known:=util.ScopedSourceAttachAnnotationVector(f.Annotations.SourceEffects(),info)
                    if !known{panic(sourceImpureEncodingUnavailable{})}
                    methodName:=name()
                    formalArgs:=vArgs
                    if receiver!=nil{
                        values:=make([]*vpr.LocalVarDecl,vArgs.Len()+1)
                        values[0]=vRecv
                        for i:=1;i<len(values);i++{values[i]=vArgs.At(i-1)}
                        formalArgs=in.NewSourceDesugarResultVectorFromMappedResult(values)
                    }
                    allPres:=sourcePureConcat(encodedPres,encodedMeasures)
                    method,known:=vpr.ScopedSourceNewDefaultMethod(methodName,vpr.ScopedSourceDefaultMethodFields{
                        Args:formalArgs.SourceEffects(),Returns:vResults.SourceEffects(),Pres:allPres.SourceEffects(),Posts:encodedPosts.SourceEffects(),Body:encodedBody.LowerSourceOption(),
                    },pos,annotated,errT)
                    if !known{panic(sourceImpureEncodingUnavailable{})}
                    return &binding{encodedBody,annotated,method}
                })
                return util.Map(mapped,func(b *binding)*vpr.Method{return b.method})
            })
        })
    })
}
