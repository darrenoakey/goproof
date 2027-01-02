// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual impure Function/Closure/Method Desugar.scala615–628,819–825,
// 4222–4261. Retained zipWithIndex, Option/Tuple2 map and unzip results;
// native compatibility projections are separate from source tuples.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
    "gobra-direct/theory"
)
type sourceParamIndexPair struct{param ast.PParameter;index int}
func sourceParameterIndexVector(params ast.SourceParameterVector)in.SourceDesugarResultVector[*sourceParamIndexPair]{
    indexed:=make([]*sourceParamIndexPair,params.Len())
    for i:=range indexed{indexed[i]=&sourceParamIndexPair{param:params.At(i),index:i}}
    return in.NewSourceDesugarResultVectorFromMappedResult(indexed)
}
func sourceFunctionOrClosureArgs(decl functionOrClosureDecl)ast.SourceParameterVector{
    switch x:=decl.(type){
    case *ast.PFunctionDecl:return x.Args
    case *ast.PClosureDecl:return x.Args
    case *ast.PClosureSpecDecl:return x.Args
    default:panic(scopedLoweringAttributionUnavailable{stage:"actual function or closure argument Vector"})
    }
}
type sourceInParamPair struct{
    par *in.ParameterIn
    sub ast.SourceAstOption[*in.LocalVar]
    nativeSub *in.LocalVar // defensive compatibility view, not source product
}
type sourceOutParamPair struct{
    par *in.ParameterOut
    sub ast.SourceAstOption[*in.LocalVar]
    nativeSub *in.LocalVar
}
func(d *desugarer)sourceInParameterD(p ast.PParameter,idx int,ti info.TypeInfo)*sourceInParamPair{
    src:=d.meta(p,ti)
    switch a:=noGhost(p).(type){
    case *ast.PNamedParameter:
        id,typ:=a.Id,a.Typ
        par:=in.NewParameterIn(d.idName(id,ti),d.typeD(d.loweringSymbType(ti,typ),theory.InParameter,src),src)
        local:=d.localAlias(d.localVarContextFreeD(id,ti),id,ti)
        sub:=ast.NewSourceAstSome(local)
        return &sourceInParamPair{par:par,sub:sub,nativeSub:local}
    case *ast.PUnnamedParameter:
        typ:=a.Typ
        par:=in.NewParameterIn(d.nm.inParam(idx,d.loweringCodeRoot(ti,p),ti),d.typeD(d.loweringSymbType(ti,typ),theory.InParameter,src),src)
        sub:=ast.NewSourceAstNone[*in.LocalVar]()
        return &sourceInParamPair{par:par,sub:sub}
    default:panic(scopedLoweringAttributionUnavailable{stage:"actual input parameter extractor"})
    }
}
func(d *desugarer)sourceOutParameterD(p ast.PParameter,idx int,ti info.TypeInfo)*sourceOutParamPair{
    src:=d.meta(p,ti)
    switch a:=noGhost(p).(type){
    case *ast.PNamedParameter:
        id,typ:=a.Id,a.Typ
        par:=in.NewParameterOut(d.idName(id,ti),d.typeD(d.loweringSymbType(ti,typ),theory.OutParameter,src),src)
        local:=d.localAlias(d.localVarContextFreeD(id,ti),id,ti)
        sub:=ast.NewSourceAstSome(local)
        return &sourceOutParamPair{par:par,sub:sub,nativeSub:local}
    case *ast.PUnnamedParameter:
        typ:=a.Typ
        par:=in.NewParameterOut(d.nm.outParam(idx,d.loweringCodeRoot(ti,p),ti),d.typeD(d.loweringSymbType(ti,typ),theory.OutParameter,src),src)
        sub:=ast.NewSourceAstNone[*in.LocalVar]()
        return &sourceOutParamPair{par:par,sub:sub}
    default:panic(scopedLoweringAttributionUnavailable{stage:"actual output parameter extractor"})
    }
}
type sourceInParamUnzip struct{
    parameters in.SourceDesugarResultVector[*in.ParameterIn]
    aliases in.SourceDesugarResultVector[ast.SourceAstOption[*in.LocalVar]]
}
type sourceInParameterResults struct{
    pairs in.SourceDesugarResultVector[*sourceInParamPair]
    unzipped *sourceInParamUnzip
}
func(d *desugarer)sourceInParametersD(params ast.SourceParameterVector,ti info.TypeInfo)sourceInParameterResults{
    indexed:=sourceParameterIndexVector(params)
    mapped:=make([]*sourceInParamPair,indexed.Len())
    for i:=range mapped{pair:=indexed.At(i);mapped[i]=d.sourceInParameterD(pair.param,pair.index,ti)}
    pairs:=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
    pars:=make([]*in.ParameterIn,pairs.Len())
    aliases:=make([]ast.SourceAstOption[*in.LocalVar],pairs.Len())
    for i:=range pars{p:=pairs.At(i);pars[i],aliases[i]=p.par,p.sub}
    unzipped:=&sourceInParamUnzip{parameters:in.NewSourceDesugarResultVectorFromMappedResult(pars),aliases:in.NewSourceDesugarResultVectorFromMappedResult(aliases)}
    return sourceInParameterResults{pairs:pairs,unzipped:unzipped}
}
func(r sourceInParameterResults)native()([]inParamWithSub,[]*in.ParameterIn){
    pairs:=make([]inParamWithSub,r.pairs.Len())
    for i:=range pairs{p:=r.pairs.At(i);pairs[i]=inParamWithSub{par:p.par,sub:p.nativeSub}}
    return pairs,r.unzipped.parameters.Values()
}
type sourceOutParamUnzip struct{
    parameters in.SourceDesugarResultVector[*in.ParameterOut]
    aliases in.SourceDesugarResultVector[ast.SourceAstOption[*in.LocalVar]]
}
type sourceOutParameterResults struct{
    pairs in.SourceDesugarResultVector[*sourceOutParamPair]
    merged in.SourceDesugarResultVector[in.AssignableVar]
    unzipped *sourceOutParamUnzip
}
func(d *desugarer)sourceImpureOutParametersD(params ast.SourceParameterVector,ti info.TypeInfo)sourceOutParameterResults{
    indexed:=sourceParameterIndexVector(params)
    mapped:=make([]*sourceOutParamPair,indexed.Len())
    for i:=range mapped{pair:=indexed.At(i);mapped[i]=d.sourceOutParameterD(pair.param,pair.index,ti)}
    pairs:=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
    // Original independent returnsMergedWithSubs.map before unzip.
    merged:=make([]in.AssignableVar,pairs.Len())
    for i:=range merged{
        p:=pairs.At(i)
        if p.sub.IsEmpty(){merged[i]=p.par}else{merged[i]=p.sub.Get()}
    }
    mergedVector:=in.NewSourceDesugarResultVectorFromMappedResult(merged)
    pars:=make([]*in.ParameterOut,pairs.Len())
    aliases:=make([]ast.SourceAstOption[*in.LocalVar],pairs.Len())
    for i:=range pars{p:=pairs.At(i);pars[i],aliases[i]=p.par,p.sub}
    unzipped:=&sourceOutParamUnzip{parameters:in.NewSourceDesugarResultVectorFromMappedResult(pars),aliases:in.NewSourceDesugarResultVectorFromMappedResult(aliases)}
    return sourceOutParameterResults{pairs:pairs,merged:mergedVector,unzipped:unzipped}
}
func(r sourceOutParameterResults)native()([]outParamWithSub,[]*in.ParameterOut){
    pairs:=make([]outParamWithSub,r.pairs.Len())
    for i:=range pairs{p:=r.pairs.At(i);pairs[i]=outParamWithSub{par:p.par,sub:p.nativeSub}}
    return pairs,r.unzipped.parameters.Values()
}

// Actual receiverD source Tuple2 and Option, captured named id/type
// before any constructor/name/type callback. The third field is ignored
// by the original extractor, not a new demand.
func(d *desugarer)sourceReceiverD(p ast.PReceiver,ti info.TypeInfo)*sourceInParamPair{
    src:=d.meta(p,ti)
    switch x:=p.(type){
    case *ast.PNamedReceiver:
        id,typ:=x.Id,x.Typ
        par:=in.NewParameterIn(d.idName(id,ti),d.typeD(d.loweringSymbType(ti,typ),theory.Receiver,src),src)
        local:=d.localAlias(d.localVarContextFreeD(id,ti),id,ti)
        sub:=ast.NewSourceAstSome(local)
        return &sourceInParamPair{par:par,sub:sub,nativeSub:local}
    case *ast.PUnnamedReceiver:
        typ:=x.Typ
        par:=in.NewParameterIn(d.nm.receiver(d.loweringCodeRoot(ti,p),ti),d.typeD(d.loweringSymbType(ti,typ),theory.Receiver,src),src)
        return &sourceInParamPair{par:par,sub:ast.NewSourceAstNone[*in.LocalVar]()}
    default:panic(scopedLoweringAttributionUnavailable{stage:"actual receiver extractor"})
    }
}
// Actual Some(singleAss(...)) allocates only after the assignment;
// None remains the actual singleton. The builder consumes Option's
// selected single/empty iterator values, preserving ordered references.
func(d *desugarer)sourceInInitOption(pair *sourceInParamPair)ast.SourceAstOption[in.Stmt]{
    if pair.sub.IsEmpty(){return ast.NewSourceAstNone[in.Stmt]()}
    p,q:=pair.par,pair.sub.Get()
    stmt:=d.singleAss(in.NewAssigneeVar(q),p,p.GetInfo())
    return ast.NewSourceAstSome[in.Stmt](stmt)
}
func sourceAppendStmtOption(out []in.Stmt,value ast.SourceAstOption[in.Stmt])[]in.Stmt{
    if value.IsEmpty(){return out}
    return append(out,value.Get())
}
func(d *desugarer)sourceReceiverInits(pair *sourceInParamPair)in.SourceDesugarResultVector[in.Stmt]{
    value:=d.sourceInInitOption(pair)
    return in.NewSourceDesugarResultVectorFromMappedResult(sourceAppendStmtOption(nil,value))
}
func(d *desugarer)sourceArgInits(pairs sourceInParameterResults)in.SourceDesugarResultVector[in.Stmt]{
    var out []in.Stmt
    for i:=0;i<pairs.pairs.Len();i++{
        v:=d.sourceInInitOption(pairs.pairs.At(i))
        out=sourceAppendStmtOption(out,v)
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func(d *desugarer)sourceResultAssignments(pairs sourceOutParameterResults)in.SourceDesugarResultVector[in.Stmt]{
    var out []in.Stmt
    for i:=0;i<pairs.pairs.Len();i++{
        pair:=pairs.pairs.At(i)
        var value ast.SourceAstOption[in.Stmt]
        if pair.sub.IsEmpty(){value=ast.NewSourceAstNone[in.Stmt]()}else{
            p,v:=pair.par,pair.sub.Get()
            stmt:=d.singleAss(in.NewAssigneeVar(p),v,p.GetInfo())
            value=ast.NewSourceAstSome[in.Stmt](stmt)
        }
        out=sourceAppendStmtOption(out,value)
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
