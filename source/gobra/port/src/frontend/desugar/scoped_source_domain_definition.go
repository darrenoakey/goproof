// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Desugar.scala3473–3503 finalizing domain source map and
// independent full args/returns unzip plus separate axiom map.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/rt"
)
func(d *desugarer)sourceDomainOutParameters(params ast.SourceParameterVector,ti info.TypeInfo)*sourceOutParamUnzip{
    indexed:=sourceParameterIndexVector(params)
    mapped:=make([]*sourceOutParamPair,indexed.Len())
    for i:=range mapped{p:=indexed.At(i);mapped[i]=d.sourceOutParameterD(p.param,p.index,ti)}
    pairs:=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
    pars:=make([]*in.ParameterOut,pairs.Len())
    subs:=make([]ast.SourceAstOption[*in.LocalVar],pairs.Len())
    for i:=range pars{p:=pairs.At(i);pars[i],subs[i]=p.par,p.sub}
    return &sourceOutParamUnzip{parameters:in.NewSourceDesugarResultVectorFromMappedResult(pars),aliases:in.NewSourceDesugarResultVectorFromMappedResult(subs)}
}
func(d *desugarer)sourceRegisterDomainDefinition(t *st.DomainT,dT *in.DomainT){
    ti:=contextInfo(t.Context()).GetTypeInfo()
    fdecls:=t.Decl().Funcs
    funcs:=make([]*in.DomainFunc,fdecls.Len())
    for i:=range funcs{
        f:=fdecls.At(i)
        src:=d.meta(f,ti)
        proxy:=d.domainFunctionProxy(st.NewScopedSourceDomainFunction(f,t.Decl(),t.Context()))
        args:=d.sourceInParametersD(f.Args,ti).unzipped.parameters
        returns:=d.sourceDomainOutParameters(f.Result.Outs,ti).parameters
        if returns.Len()==0{panic(rt.NewNoSuchElementException("empty.head"))}
        funcs[i]=in.NewSourceDomainFunc(proxy,args,returns.At(0),src)
    }
    fvector:=in.NewSourceDesugarResultVectorFromMappedResult(funcs)
    adecls:=t.Decl().Axioms
    axioms:=make([]*in.DomainAxiom,adecls.Len())
    for i:=range axioms{
        ax:=adecls.At(i)
        src:=d.meta(ax,ti)
        specCtx:=&functionContext{ret:func([]in.Expr,sourceMeta)in.Stmt{return in.NewSourceWriterSeqn(in.NewSourceDesugarResultVectorFromMappedResult[in.Stmt](nil),src)}}
        axioms[i]=in.NewDomainAxiom(d.pureExprD(specCtx,d.info,ax.Exp),src)
    }
    avector:=in.NewSourceDesugarResultVectorFromMappedResult(axioms)
    d.addMember(in.NewSourceDomainDefinition(dT.Name,in.SourceDomainDefinitionFields{Funcs:fvector,Axioms:avector},d.meta(t.Decl(),ti)))
}
