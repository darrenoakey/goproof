// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual DomainEncoding.scala37–67 retained source function/axiom map,
// Writer sequence, and actual marked Silver Domain vector constructor.
// DomainFunc inner fields/source type callbacks remain separate seams.
package encodings
import(
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/translator/context"
    "gobra-direct/translator/names"
    "gobra-direct/translator/util"
    vpr "gobra-direct/viper/silver"
)
func sourceEncodeDomainDefinition(domain *in.DomainDefinition,ctx context.Context)util.MemberWriter[[]vpr.Member]{
    name:=domain.Name
    pos,info,errT:=domainMeta(domain)
    f,known:=domain.ScopedSourceDomainFields()
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source DomainDefinition fields"})}
    funcs:=make([]*vpr.DomainFunc,f.Funcs.Len())
    for i:=range funcs{
        fn:=f.Funcs.At(i)
        fp,fi,fe:=domainMeta(fn)
        args,known:=fn.ScopedSourceDomainArgs()
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source DomainFunc args"})}
        formals:=make([]*vpr.LocalVarDecl,args.Len())
        for j:=range formals{formals[j]=ctx.Variable(args.At(j))}
        formalVector:=in.NewSourceDesugarResultVectorFromMappedResult(formals)
        resultType:=ctx.Typ(fn.Results.GetTyp())
        funcDecl,known:=vpr.NewScopedSourceDomainFuncVector(fn.Name.Name,formalVector.SourceEffects(),resultType,fp,fi,name,fe)
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source DomainFunc formal fields"})}
        funcs[i]=funcDecl
    }
    vector:=in.NewSourceDesugarResultVectorFromMappedResult(funcs)
    defaultFunc,known:=vpr.NewScopedSourceDefaultDomainFunc(names.DfltDomainValue(name),domainType(name),pos,info,name,errT)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual default DomainFunc fields"})}
    axioms:=make([]util.MemberWriter[vpr.DomainAxiom],f.Axioms.Len())
    for i:=range axioms{
        ax:=f.Axioms.At(i)
        ap,ai,ae:=domainMeta(ax)
        body:=util.MemberPure(ctx.Expression(ax.Expr))
        axioms[i]=util.Map(body,func(exp vpr.Exp)vpr.DomainAxiom{return vpr.NewAnonymousDomainAxiom(exp,ap,ai,name,ae)})
    }
    writer:=util.ScopedSourceSequenceWriters(in.NewSourceDesugarResultVectorFromMappedResult(axioms))
    return util.SourceMemberVectorMap(writer,func(axs in.SourceDesugarResultVector[vpr.DomainAxiom])in.SourceDesugarResultVector[vpr.Member]{
        // Actual Vector :+ default constructor after completed axioms.
        // Positive fresh outer even wider backing; physical radix held.
        allFns:=in.NewSourceDesugarResultVectorFromMappedResult(append(vector.Values(),defaultFunc))
        d,known:=vpr.NewScopedSourceVectorDomain(name,vpr.ScopedSourceDomainVectorFields{Functions:allFns.SourceEffects(),Axioms:axs.SourceEffects()},pos,info,errT)
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source Silver Domain vector constructor"})}
        return in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Member{d})
    })
}
