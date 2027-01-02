// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual pure Function/Closure/Method Desugar.scala749–805,929–984.
// Selected strict parameter tuples, source spec/captured vectors and
// body Option; current final internal member constructor projection
// remains a distinct migration boundary.
package desugar

import(
    "strings"
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)

type sourcePureOutParameters struct{
    pairs in.SourceDesugarResultVector[*sourceOutParamPair]
    unzipped *sourceOutParamUnzip
}
func(d *desugarer)sourcePureOutParametersD(params ast.SourceParameterVector,ti info.TypeInfo)sourcePureOutParameters{
    indexed:=sourceParameterIndexVector(params)
    mapped:=make([]*sourceOutParamPair,indexed.Len())
    for i:=range mapped{p:=indexed.At(i);mapped[i]=d.sourceOutParameterD(p.param,p.index,ti)}
    pairs:=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
    pars:=make([]*in.ParameterOut,pairs.Len())
    aliases:=make([]ast.SourceAstOption[*in.LocalVar],pairs.Len())
    for i:=range pars{p:=pairs.At(i);pars[i],aliases[i]=p.par,p.sub}
    // Pure original has no impure returnsMergedWithSubs map.
    return sourcePureOutParameters{pairs,&sourceOutParamUnzip{
        in.NewSourceDesugarResultVectorFromMappedResult(pars),in.NewSourceDesugarResultVectorFromMappedResult(aliases),
    }}
}
func(d *desugarer)sourcePureBindIn(ctx *functionContext,params ast.SourceParameterVector,source sourceInParameterResults,ti info.TypeInfo){
    type pair struct{param ast.PParameter;translated *sourceInParamPair}
    mapped:=make([]*pair,min(params.Len(),source.pairs.Len()))
    for i:=range mapped{mapped[i]=&pair{params.At(i),source.pairs.At(i)}}
    zipped:=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
    for i:=0;i<zipped.Len();i++{p:=zipped.At(i);if n,ok:=noGhost(p.param).(*ast.PNamedParameter);ok{d.loweringAddSubst(ctx,n.Id,p.translated.par,ti)}}
}
func(d *desugarer)sourcePureBindOut(ctx *functionContext,params ast.SourceParameterVector,source sourcePureOutParameters,ti info.TypeInfo){
    type pair struct{param ast.PParameter;translated *sourceOutParamPair}
    mapped:=make([]*pair,min(params.Len(),source.pairs.Len()))
    for i:=range mapped{mapped[i]=&pair{params.At(i),source.pairs.At(i)}}
    zipped:=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
    for i:=0;i<zipped.Len();i++{p:=zipped.At(i);if n,ok:=noGhost(p.param).(*ast.PNamedParameter);ok{d.loweringAddSubst(ctx,n.Id,p.translated.par,ti)}}
}
func(d *desugarer)sourcePureBodyD(ctx *functionContext,ti info.TypeInfo,body ast.SourceAstOption[*ast.SourceBodyPair],returns in.SourceDesugarResultVector[*in.ParameterOut])ast.SourceAstOption[in.Expr]{
    if body.IsEmpty(){return ast.NewSourceAstNone[in.Expr]()}
    stmts:=body.Get().Second().NonEmptyStmts()
    if stmts.Len()==1{
        if ret,ok:=stmts.At(0).(*ast.PReturn);ok{
            exps:=ret.Exps
            if exps.Len()==1{
                res:=d.pureExprD(ctx,ti,exps.At(0))
                typ:=res.GetTyp()
                if returns.Len()==0{panic(rt.NewNoSuchElementException("empty.head"))}
                result:=d.implicitConversion(typ,returns.At(0).GetTyp(),res)
                return ast.NewSourceAstSome[in.Expr](result)
            }
        }
    }
    // Prior native formatter projection remains unqualified.
    rendered:=make([]string,0,stmts.Len())
    for _,s:=range stmts.Values(){rendered=append(rendered,s.String())}
    util.Violation("unexpected pure function body: Vector("+strings.Join(rendered,", ")+")")
    panic(scopedLoweringAttributionUnavailable{stage:"actual pure body violation"})
}
type sourcePureFunctionFields struct{
    args in.SourceDesugarResultVector[*in.ParameterIn]
    captured in.SourceDesugarResultVector[*sourceCapturedAliasEntry]
    results in.SourceDesugarResultVector[*in.ParameterOut]
    pres,posts in.SourceDesugarResultVector[in.Assertion]
    termination in.SourceDesugarResultVector[in.TerminationMeasure]
    annotations in.SourceDesugarResultVector[*util.BackendAnnotation]
    body ast.SourceAstOption[in.Expr]
    opaque bool
}
func sourcePureBodyProjection(body ast.SourceAstOption[in.Expr])in.ExprOpt{
    if body.IsEmpty(){return in.ExprOpt{}}
    return in.ExprOpt{Value:body.Get(),Defined:true}
}
func(p *sourcePureFunctionFields)memberFields()in.SourcePureMemberFields{
    return in.SourcePureMemberFields{Args:p.args,Results:p.results,Pres:p.pres,Posts:p.posts,Termination:p.termination,Annotations:p.annotations,Body:p.body}
}
func(p *sourcePureFunctionFields)native()pureFunctionInfo{
    return pureFunctionInfo{source:p,args:p.args.Values(),captured:sourceCapturedAliasProjection(p.captured),results:p.results.Values(),pres:p.pres.Values(),
        posts:p.posts.Values(),terminationMeasures:p.termination.Values(),backendAnnotations:p.annotations.Values(),body:sourcePureBodyProjection(p.body),isOpaque:p.opaque}
}
func(d *desugarer)sourcePureFunctionMemberOrLitD(decl functionOrClosureDecl,fsrc sourceMeta,outerCtx *functionContext,ti info.TypeInfo)pureFunctionInfo{
    rt.Require(decl.GetSpec().IsPure,nil)
    args:=d.sourceInParametersD(sourceFunctionOrClosureArgs(decl),ti)
    captured:=d.sourceCapturedVarsD(decl,ti)
    returns:=d.sourcePureOutParametersD(decl.GetResult().Outs,ti)
    ctx:=outerCtx.copyWith(dummyReturn(fsrc))
    d.sourcePureBindIn(ctx,sourceFunctionOrClosureArgs(decl),args,ti)
    d.sourceCapturedSpecBind(ctx,captured,ti)
    d.sourcePureBindOut(ctx,decl.GetResult().Outs,returns,ti)
    pres:=d.sourceSpecificationsD(ctx,ti,decl.GetSpec().SourcePresExpressions())
    posts:=d.sourceSpecificationsD(ctx,ti,decl.GetSpec().SourcePostsExpressions())
    termination:=d.sourceTerminationMeasuresD(ctx,ti,decl.GetSpec().TerminationMeasures)
    opaque:=decl.GetSpec().IsOpaque
    aliases:=d.sourceCapturedAliasesD(captured,outerCtx,ti)
    body:=d.sourcePureBodyD(ctx,ti,functionOrClosureBody(decl),returns.unzipped.parameters)
    annotations:=d.sourceBackendAnnotations(decl.GetSpec().BackendAnnotations)
    return (&sourcePureFunctionFields{args.unzipped.parameters,aliases,returns.unzipped.parameters,pres,posts,termination,annotations,body,opaque}).native()
}
func(d *desugarer)sourcePureMethodD(decl *ast.PMethodDecl)*in.PureMethod{
    rt.Require(decl.Spec.IsPure,nil)
    name:=d.methodProxyD(decl,d.info)
    fsrc:=d.meta(decl,d.info)
    receiver:=d.sourceReceiverD(decl.Receiver,d.info)
    recv:=receiver.par
    args:=d.sourceInParametersD(decl.Args,d.info)
    returns:=d.sourcePureOutParametersD(decl.Result.Outs,d.info)
    ctx:=emptyFunctionContext().copyWith(dummyReturn(fsrc))
    d.sourcePureBindIn(ctx,decl.Args,args,d.info)
    // Actual match receiver and original translated receiver tuple.
    if r,ok:=noGhost(decl.Receiver).(*ast.PNamedReceiver);ok{d.loweringAddSubst(ctx,r.Id,receiver.par,d.info)}
    d.sourcePureBindOut(ctx,decl.Result.Outs,returns,d.info)
    pres:=d.sourceSpecificationsD(ctx,d.info,decl.Spec.SourcePresExpressions())
    posts:=d.sourceSpecificationsD(ctx,d.info,decl.Spec.SourcePostsExpressions())
    _,isInterface:=d.interfaceType(recv.GetTyp());rt.Assert(!isInterface,nil)
    termination:=d.sourceTerminationMeasuresD(ctx,d.info,decl.Spec.TerminationMeasures)
    opaque:=decl.Spec.IsOpaque
    body:=d.sourcePureBodyD(ctx,d.info,decl.Body,returns.unzipped.parameters)
    annotations:=d.sourceBackendAnnotations(decl.Spec.BackendAnnotations)
    return in.NewSourcePureMethod(recv,name,in.SourcePureMemberFields{Args:args.unzipped.parameters,Results:returns.unzipped.parameters,Pres:pres,Posts:posts,Termination:termination,Annotations:annotations,Body:body},opaque,fsrc)
}
