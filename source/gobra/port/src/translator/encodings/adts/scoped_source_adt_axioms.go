// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Actual AdtEncoding.scala150–292 selected axiom collection operations
// and final Domain producer. Inner DomainFuncApp/Trigger/Forall/
// bigAnd/bigOr list/metadata constructors still use existing unqualified
// native projection at their own seams, not a broad AST source claim.
package adts
import(
    "math/big"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/translator/context"
    "gobra-direct/translator/encodings/combinators"
    "gobra-direct/translator/util"
    "gobra-direct/viper/deps/sourcewriterlist"
    gobrautil "gobra-direct/util"
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)
func sourceAdtClauseMap[A any](v in.SourceAdtDefinitionClauseVector,f func(*in.AdtClause)A)in.SourceDesugarResultVector[A]{
    var out []A
    v.Each(func(c *in.AdtClause){out=append(out,f(c))})
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func sourceAdtFieldMap[A any](c *in.AdtClause,f func(*in.Field)A)in.SourceDesugarResultVector[A]{
    fields:=sourceAdtClauseFields(c)
    var out []A
    if !fields.Each(func(x *in.Field)bool{out=append(out,f(x));return true}){panic(in.ScopedLookupTableUnavailable{Stage:"actual ADT source field map"})}
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func sourceAdtMap[A,B any](v in.SourceDesugarResultVector[A],f func(A)B)in.SourceDesugarResultVector[B]{
    out:=make([]B,v.Len());for i:=range out{out[i]=f(v.At(i))}
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
type sourceAdtPair[A,B any]struct{a A;b B}
func sourceAdtZip[A,B any](a in.SourceDesugarResultVector[A],b in.SourceDesugarResultVector[B])in.SourceDesugarResultVector[*sourceAdtPair[A,B]]{
    n:=a.Len();if b.Len()<n{n=b.Len()}
    out:=make([]*sourceAdtPair[A,B],n)
    for i:=range out{out[i]=&sourceAdtPair[A,B]{a.At(i),b.At(i)}}
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func sourceAdtLocalRefs(v in.SourceDesugarResultVector[*vpr.LocalVarDecl])in.SourceDesugarResultVector[vpr.Exp]{
    return sourceAdtMap(v,func(d *vpr.LocalVarDecl)vpr.Exp{return d.LocalVar()})
}
func sourceAdtAxiomsAndDomain(adt *in.AdtDefinition,prefix *sourceAdtMemberFunctions,leafCtx combinators.Context,ctx context.Context,name string,adtT vpr.Type,adtDecl func(vpr.Position,vpr.Info,vpr.ErrorTrafo)*vpr.LocalVarDecl,aPos vpr.Position,aInfo vpr.Info,aErrT vpr.ErrorTrafo)util.MemberWriter[[]vpr.Member]{
    clauses,known:=adt.SourceDefinitionClauses();if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual ADT axiom clauses"})}
    constructorAxioms:=sourceAdtClauseMap(clauses,func(c *in.AdtClause)*vpr.AnonymousDomainAxiom{
        pos,info,errT:=adtMeta(c)
        decls:=sourceAdtFieldDecls(c,leafCtx)
        args:=sourceAdtLocalRefs(decls)
        clauseName:=c.Name.GetName()
        construct:=constructor(clauseName,name,args.Values(),pos,info,errT)
        trigger:=vpr.NewTrigger([]vpr.Exp{construct},pos,info,errT)
        discriminatorOverConstructor:=discriminator(clauseName,name,construct,pos,info,errT)
        destructors:=sourceAdtFieldMap(c,func(field *in.Field)vpr.Exp{return destructor(field.Name,name,construct,leafCtx.Typ(field.Typ),pos,info,errT)})
        if sourceAdtClauseFields(c).Len()!=0{
            pairs:=sourceAdtZip(destructors,args)
            equalities:=sourceAdtMap(pairs,func(p *sourceAdtPair[vpr.Exp,vpr.Exp])vpr.Exp{return vpr.NewEqCmp(p.a,p.b,pos,info,errT)})
            body:=util.BigAnd(sourceAdtPrepend(discriminatorOverConstructor,equalities).Values(),pos,info,errT)
            return vpr.NewAnonymousDomainAxiom(vpr.NewForall(decls.Values(),[]*vpr.Trigger{trigger},body,pos,info,errT),pos,info,name,errT)
        }
        return vpr.NewAnonymousDomainAxiom(discriminatorOverConstructor,pos,info,name,errT)
    })
    // Actual complete filter BEFORE any next metadata/callback.
    filtered:=clauses.Filter(func(c *in.AdtClause)bool{return sourceAdtClauseFields(c).Len()!=0})
    destructorAxioms:=sourceAdtClauseMap(filtered,func(c *in.AdtClause)*vpr.AnonymousDomainAxiom{
        pos,info,errT:=adtMeta(c)
        clauseName:=c.Name.GetName()
        variableDecl:=adtDecl(pos,info,errT)
        variable:=variableDecl.LocalVar()
        destructors:=sourceAdtFieldMap(c,func(field *in.Field)vpr.Exp{return destructor(field.Name,name,variable,leafCtx.Typ(field.Typ),pos,info,errT)})
        triggers:=sourceAdtMap(destructors,func(d vpr.Exp)*vpr.Trigger{return vpr.NewTrigger([]vpr.Exp{d},pos,info,errT)})
        body:=vpr.NewImplies(discriminator(clauseName,name,variable,pos,info,errT),vpr.NewEqCmp(variable,constructor(clauseName,name,destructors.Values(),pos,info,errT),pos,info,errT),pos,info,errT)
        return vpr.NewAnonymousDomainAxiom(vpr.NewForall([]*vpr.LocalVarDecl{variableDecl},triggers.Values(),body,pos,info,errT),pos,info,name,errT)
    })
    // Original exclusive axiom then separate rank function constructor.
    variableDecl:=adtDecl(aPos,aInfo,aErrT)
    variable:=variableDecl.LocalVar()
    triggerExp:=tag(name,variable,aPos,aInfo,aErrT)
    trigger:=vpr.NewTrigger([]vpr.Exp{triggerExp},aPos,aInfo,aErrT)
    equalities:=sourceAdtClauseMap(clauses,func(c *in.AdtClause)vpr.Exp{
        pos,info,errT:=adtMeta(c);clauseName:=c.Name.GetName()
        args:=sourceAdtFieldMap(c,func(field *in.Field)vpr.Exp{
            fp,fi,fe:=adtMeta(field);return destructor(field.Name,name,variable,leafCtx.Typ(field.Typ),fp,fi,fe)
        })
        return vpr.NewEqCmp(variable,constructor(clauseName,name,args.Values(),pos,info,errT),pos,info,errT)
    })
    exclusive:=vpr.NewAnonymousDomainAxiom(vpr.NewForall([]*vpr.LocalVarDecl{variableDecl},[]*vpr.Trigger{trigger},util.BigOr(equalities.Values(),aPos,aInfo,aErrT),aPos,aInfo,aErrT),aPos,aInfo,name,aErrT)
    rankName:=adtRankFuncName(name)
    rankType:=adtType(name)
    rankDecl:=vpr.NewLocalVarDecl("x",rankType,aPos,aInfo,aErrT)
    rankArgs:=sourcewriterlist.Cons(rankDecl,sourcewriterlist.Nil[*vpr.LocalVarDecl]())
    rank:=sourceAdtRequireDomainFunc(vpr.NewScopedSourceDomainFuncList(rankName,rankArgs,vpr.Int,false,aPos,aInfo,name,aErrT))
    boundVar:=vpr.NewLocalVarDecl("x",adtT,aPos,aInfo,aErrT)
    rankApp:=applyRankFunc(name,boundVar.LocalVar(),aPos,aInfo,aErrT)
    boundTrigger:=vpr.NewTrigger([]vpr.Exp{rankApp},aPos,aInfo,aErrT)
    boundBody:=vpr.NewForall([]*vpr.LocalVarDecl{boundVar},[]*vpr.Trigger{boundTrigger},vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0),aPos,aInfo,aErrT),rankApp,aPos,aInfo,aErrT),aPos,aInfo,aErrT)
    bounded:=vpr.NewAnonymousDomainAxiom(boundBody,aPos,aInfo,name,aErrT)
    // Actual clause zip constructors complete before its flatMap.
    n:=clauses.Len();if prefix.constructors.Len()<n{n=prefix.constructors.Len()}
    pairs:=make([]*sourceAdtPair[*in.AdtClause,*vpr.DomainFunc],n)
    for i:=range pairs{pairs[i]=&sourceAdtPair[*in.AdtClause,*vpr.DomainFunc]{clauses.At(i),prefix.constructors.At(i)}}
    zipped:=in.NewSourceDesugarResultVectorFromMappedResult(pairs)
    var ranks []*vpr.AnonymousDomainAxiom
    for i:=0;i<zipped.Len();i++{
        pair:=zipped.At(i);clause,cons:=pair.a,pair.b
        variables:=sourceAdtFieldDecls(clause,leafCtx)
        consName:=cons.Name()
        refs:=sourceAdtLocalRefs(variables)
        constApp:=vpr.NewDomainFuncApp(consName,refs.Values(),rt.EmptyMap[*vpr.TypeVar,vpr.Type](),aPos,aInfo,adtT,name,aErrT)
        rankOfConst:=applyRankFunc(name,constApp,aPos,aInfo,aErrT)
        tr:=vpr.NewTrigger([]vpr.Exp{rankOfConst},aPos,aInfo,aErrT)
        types:=sourceAdtFieldMap(clause,func(f *in.Field)in.Type{return context.UnderlyingType(ctx,f.GetTyp())})
        typedVars:=sourceAdtZip(types,variables)
        var selected []*vpr.AnonymousDomainAxiom
        for j:=0;j<typedVars.Len();j++{
            p:=typedVars.At(j)
            if t,ok:=p.a.(*in.AdtT);ok{
                paramRank:=applyRankFunc(t.Name,p.b.LocalVar(),aPos,aInfo,aErrT)
                body:=vpr.NewLtCmp(paramRank,rankOfConst,aPos,aInfo,aErrT)
                ax:=vpr.NewForall(variables.Values(),[]*vpr.Trigger{tr},body,aPos,aInfo,aErrT)
                selected=append(selected,vpr.NewAnonymousDomainAxiom(ax,aPos,aInfo,name,aErrT))
            }
        }
        group:=in.NewSourceDesugarResultVectorFromMappedResult(selected)
        for j:=0;j<group.Len();j++{ranks=append(ranks,group.At(j))}
    }
    rankAxioms:=sourceAdtPrepend(bounded,in.NewSourceDesugarResultVectorFromMappedResult(ranks))
    // Final original functions concat first, independent axiom concat.
    functions:=sourceAdtFunctionConcat(prefix,rank)
    axioms:=sourceAdtConcat(sourceAdtConcat(sourceAdtPrepend(exclusive,constructorAxioms),destructorAxioms),rankAxioms)
    widened,known:=gobrautil.SourceWriterVectorCovariantView[*vpr.AnonymousDomainAxiom,vpr.DomainAxiom](axioms.SourceEffects())
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual ADT DomainAxiom Vector covariance"})}
    domain,known:=vpr.NewScopedSourceVectorDomain(name,vpr.ScopedSourceDomainVectorFields{Functions:functions.SourceEffects(),Axioms:widened},aPos,aInfo,aErrT)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual ADT Domain source vector constructor"})}
    return util.SourceMemberVectorUnit(in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Member{domain}))
}
