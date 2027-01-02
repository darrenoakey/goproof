// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Actual AdtEncoding.scala94–150 retained clause/field mapping and
// separate constructor/destructor/default/tag/unique clause tag fields.
// Axiom and rank source producers are independent pending seams.
package adts
import(
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/translator/encodings/combinators"
    "gobra-direct/translator/names"
    "gobra-direct/viper/deps/sourcewriterlist"
    vpr "gobra-direct/viper/silver"
)
type sourceAdtMemberFunctions struct{
    constructors,destructors,clauseTags in.SourceDesugarResultVector[*vpr.DomainFunc]
    defaultFunc,tagFunc *vpr.DomainFunc
}
func sourceAdtClauseFields(c *in.AdtClause)in.SourceStructFieldsVector{
    v,known:=c.SourceDefinitionArgs();if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual ADT clause field Vector"})};return v
}
func sourceAdtFieldDecls(clause *in.AdtClause,ctx combinators.Context)in.SourceDesugarResultVector[*vpr.LocalVarDecl]{
    pos,info,errT:=adtMeta(clause)
    fields:=sourceAdtClauseFields(clause)
    values:=make([]*vpr.LocalVarDecl,0,fields.Len())
    if !fields.Each(func(field *in.Field)bool{values=append(values,vpr.NewLocalVarDecl(field.Name,ctx.Typ(field.Typ),pos,info,errT));return true}){
        panic(in.ScopedLookupTableUnavailable{Stage:"actual ADT field declaration map"})
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(values)
}
func sourceAdtRequireDomainFunc(f *vpr.DomainFunc,known bool)*vpr.DomainFunc{
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual ADT DomainFunc constructor"})};return f
}
func sourceAdtFunctions(adt *in.AdtDefinition,ctx combinators.Context,adtName string,adtT vpr.Type,adtDecl func(vpr.Position,vpr.Info,vpr.ErrorTrafo)*vpr.LocalVarDecl,aPos vpr.Position,aInfo vpr.Info,aErrT vpr.ErrorTrafo)*sourceAdtMemberFunctions{
    clauses,known:=adt.SourceDefinitionClauses();if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual ADT definition clause Vector"})}
    var constructors []*vpr.DomainFunc
    clauses.Each(func(c *in.AdtClause){
        pos,info,errT:=adtMeta(c)
        name:=names.ConstructorAdtName(adtName,c.Name.GetName())
        declarations:=sourceAdtFieldDecls(c,ctx)
        f,k:=vpr.NewScopedSourceDomainFuncVector(name,declarations.SourceEffects(),adtT,pos,info,adtName,errT)
        constructors=append(constructors,sourceAdtRequireDomainFunc(f,k))
    })
    cvector:=in.NewSourceDesugarResultVectorFromMappedResult(constructors)
    var destructors []*vpr.DomainFunc
    clauses.Each(func(c *in.AdtClause){
        fields:=sourceAdtClauseFields(c)
        var entries []*vpr.DomainFunc
        if !fields.Each(func(field *in.Field)bool{
            pos,info,errT:=adtMeta(field)
            name:=names.DestructorAdtName(adtName,field.Name)
            args:=sourcewriterlist.Cons(adtDecl(pos,info,errT),sourcewriterlist.Nil[*vpr.LocalVarDecl]())
            typ:=ctx.Typ(field.Typ)
            f,k:=vpr.NewScopedSourceDomainFuncList(name,args,typ,false,pos,info,adtName,errT)
            entries=append(entries,sourceAdtRequireDomainFunc(f,k));return true
        }){panic(in.ScopedLookupTableUnavailable{Stage:"actual ADT destructors field map"})}
        vector:=in.NewSourceDesugarResultVectorFromMappedResult(entries)
        for i:=0;i<vector.Len();i++{destructors=append(destructors,vector.At(i))}
    })
    dvector:=in.NewSourceDesugarResultVectorFromMappedResult(destructors)
    defaultFunc:=sourceAdtRequireDomainFunc(vpr.NewScopedSourceDefaultDomainFunc(names.DfltAdtValue(adtName),adtT,aPos,aInfo,adtName,aErrT))
    tagName:=names.TagAdtFunction(adtName)
    tagArgs:=sourcewriterlist.Cons(adtDecl(aPos,aInfo,aErrT),sourcewriterlist.Nil[*vpr.LocalVarDecl]())
    tagFunc:=sourceAdtRequireDomainFunc(vpr.NewScopedSourceDomainFuncList(tagName,tagArgs,vpr.Int,false,aPos,aInfo,adtName,aErrT))
    var tags []*vpr.DomainFunc
    clauses.Each(func(c *in.AdtClause){
        pos,info,errT:=adtMeta(c)
        name:=names.AdtClauseTagFunction(adtName,c.Name.GetName())
        tags=append(tags,sourceAdtRequireDomainFunc(vpr.NewScopedSourceDomainFuncList(name,sourcewriterlist.Nil[*vpr.LocalVarDecl](),vpr.Int,true,pos,info,adtName,errT)))
    })
    return &sourceAdtMemberFunctions{constructors:cvector,destructors:dvector,clauseTags:in.NewSourceDesugarResultVectorFromMappedResult(tags),defaultFunc:defaultFunc,tagFunc:tagFunc}
}
// Actual right-associative three +: operators then two independent
// Vector++ operations. Each positive prepend/concat fresh outer,
// empty side retains actual operand. Radix backing held.
func sourceAdtPrepend[A any](x A,v in.SourceDesugarResultVector[A])in.SourceDesugarResultVector[A]{
    return in.NewSourceDesugarResultVectorFromMappedResult(append([]A{x},v.Values()...))
}
func sourceAdtConcat[A any](a,b in.SourceDesugarResultVector[A])in.SourceDesugarResultVector[A]{
    if b.Len()==0{return a};if a.Len()==0{return b}
    return in.NewSourceDesugarResultVectorFromMappedResult(append(a.Values(),b.Values()...))
}
func sourceAdtFunctionConcat(f *sourceAdtMemberFunctions,rank *vpr.DomainFunc)in.SourceDesugarResultVector[*vpr.DomainFunc]{
    // Scala right-associative evaluation captures arguments before
    // invocation; all three values are already original retained vals.
    v:=sourceAdtPrepend(f.tagFunc,f.clauseTags)
    v=sourceAdtPrepend(rank,v)
    v=sourceAdtPrepend(f.defaultFunc,v)
    return sourceAdtConcat(sourceAdtConcat(v,f.constructors),f.destructors)
}
