// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original Rewritable.withChildren selected changed DomainFunc and
// named/unnamed declaration primary fields and retained metadata.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceDomainInstanceChangedDecl(n Node,mapped sourcewriterlist.List[any])(Node,bool){
    if !sourcePureFunctionNodeOwned(n)||!mapped.Known(){return nil,false}
    count:=mapped.Len();switch n.(type){case *LocalVarDecl:if count!=2{return nil,false};case *UnnamedLocalVarDecl:if count!=1{return nil,false};default:return nil,false}
    _=RewritableObj.primaryConstructors(n)
    initial:=sourcewriterlist.Nil[any]();if !initial.IsEmpty(){return nil,false}
    raw:=n.GetMetadata();if len(raw)!=3{return nil,false}
    pos,k:=raw[0].(Position);if !k{return nil,false};info,k:=raw[1].(Info);if !k{return nil,false};errT,k:=raw[2].(ErrorTrafo);if !k{return nil,false}
    all:=sourcewriterlist.Concat(mapped,sourcewriterlist.Literal[any](pos,info,errT));a:=all.Values();if len(a)!=count+3{return nil,false}
    typ,k:=a[count-1].(Type);if !k||!sourceDomainGroundTypeKnown(typ){return nil,false}
    if count==1{v:=NewUnnamedLocalVarDecl(typ,pos,info,errT);return v,sourcePureFunctionNodeOwned(v)}
    name,k:=a[0].(string);if !k{return nil,false}
    v:=NewLocalVarDecl(name,typ,pos,info,errT);return v,sourcePureFunctionNodeOwned(v)
}
func sourceDomainInstanceChangedFunc(x *DomainFunc,mapped sourcewriterlist.List[any])(Node,bool){
    if !scopedSourceDomainFuncKnown(x)||!mapped.Known()||mapped.Len()!=5{return nil,false}
    o:=x.sourceDomainFunc
    // Original changed mirror first, empty second-primary sequence,
    // then special DomainMember metadata pos,info,domainName,errT.
    _=RewritableObj.primaryConstructors(x)
    initial:=sourcewriterlist.Nil[any]();if !initial.IsEmpty(){return nil,false}
    meta:=sourcewriterlist.Literal[any](x.Pos(),x.Info(),x.DomainName(),x.ErrT())
    all:=sourcewriterlist.Concat(mapped,meta);a:=all.Values();if len(a)!=9{return nil,false}
    name,k:=a[0].(string);if !k{return nil,false}
    typ,k:=a[2].(Type);if !k||!sourceDomainGroundTypeKnown(typ){return nil,false}
    unique,k:=a[3].(bool);if !k{return nil,false}
    interpretation,k:=a[4].(sourceoption.Option[string]);if !k||!interpretation.Known(){return nil,false}
    pos,k:=a[5].(Position);if !k{return nil,false};info,k:=a[6].(Info);if !k{return nil,false}
    domain,k:=a[7].(string);if !k{return nil,false};errT,k:=a[8].(ErrorTrafo);if !k{return nil,false}
    if o.parsed{
        erased,k:=a[1].(sourcewriterlist.List[AnyLocalVarDecl]);if !k{return nil,false}
        args,k:=sourcewriterlist.NarrowView[AnyLocalVarDecl,sourceParsedDomainFuncArg](erased);if !k{return nil,false}
        return NewScopedSourceParsedDomainFunc(name,args,typ,unique,interpretation,pos,info,domain,errT)
    }
    if !interpretation.IsEmpty(){return nil,false}
    if o.vector{
        if unique{return nil,false}
        erased,k:=a[1].(sourcewritervec.SourceWriterEffectVector[AnyLocalVarDecl]);if !k{return nil,false}
        args,k:=sourcewritervec.NarrowView[AnyLocalVarDecl,*LocalVarDecl](erased);if !k{return nil,false}
        return NewScopedSourceDomainFuncVector(name,args,typ,pos,info,domain,errT)
    }
    erased,k:=a[1].(sourcewriterlist.List[AnyLocalVarDecl]);if !k{return nil,false}
    args,k:=sourcewriterlist.NarrowView[AnyLocalVarDecl,*LocalVarDecl](erased);if !k{return nil,false}
    return NewScopedSourceDomainFuncList(name,args,typ,unique,pos,info,domain,errT)
}
