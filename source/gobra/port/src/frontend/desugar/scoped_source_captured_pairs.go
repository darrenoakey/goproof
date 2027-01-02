// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual impure closure captured attr/map/unzip, context zips, inits,
// captured aliases complete map then zip and body source Vec fields.
// Desugar.scala618–624,657–661,684–687,704–722,3148–3158.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
    "gobra-direct/util"
)
type sourceCapturedPair struct{par *in.ParameterIn;sub *in.LocalVar}
type sourceCapturedUnzip struct{
    parameters in.SourceDesugarResultVector[*in.ParameterIn]
    aliases in.SourceDesugarResultVector[in.BlockDeclaration]
}
type sourceCapturedResults struct{
    ids in.SourceDesugarResultVector[ast.PIdnNode]
    pairs in.SourceDesugarResultVector[*sourceCapturedPair]
    unzipped *sourceCapturedUnzip
}
func(d *desugarer)sourceCapturedVarsD(decl functionOrClosureDecl,ti info.TypeInfo)sourceCapturedResults{
    a:=d.scopedAttribution
    if a==nil{panic(scopedLoweringAttributionUnavailable{stage:"actual captured source owner"})}
    var actual util.SourceWriterEffectVector[ast.PIdnNode]
    if c,ok:=decl.(*ast.PClosureDecl);ok{
        actual=a.owner(ti).ScopedCapturedLocalVariablesSourceIn(a.scope,c)
    }else{actual=util.SourceWriterVectorFromMappedResult[ast.PIdnNode](ast.SourceCanonicalVector0Reference(),nil)}
    ids:=in.NewSourceDesugarResultVectorFromEffects(actual)
    mapped:=make([]*sourceCapturedPair,ids.Len())
    for i:=range mapped{
        par,sub:=d.capturedVarD(ids.At(i))
        mapped[i]=&sourceCapturedPair{par:par,sub:sub}
    }
    pairs:=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
    pars:=make([]*in.ParameterIn,pairs.Len())
    aliases:=make([]in.BlockDeclaration,pairs.Len())
    for i:=range pars{p:=pairs.At(i);pars[i],aliases[i]=p.par,p.sub}
    unzipped:=&sourceCapturedUnzip{parameters:in.NewSourceDesugarResultVectorFromMappedResult(pars),aliases:in.NewSourceDesugarResultVectorFromMappedResult(aliases)}
    return sourceCapturedResults{ids:ids,pairs:pairs,unzipped:unzipped}
}
func(d *desugarer)sourceCapturedSpecBind(ctx *functionContext,c sourceCapturedResults,ti info.TypeInfo){
    type pair struct{id ast.PIdnNode;capturedPair *sourceCapturedPair}
    zipped:=make([]*pair,min(c.ids.Len(),c.pairs.Len()))
    for i:=range zipped{zipped[i]=&pair{id:c.ids.At(i),capturedPair:c.pairs.At(i)}}
    actual:=in.NewSourceDesugarResultVectorFromMappedResult(zipped)
    for i:=0;i<actual.Len();i++{p:=actual.At(i);d.addCapturedVar(ctx,p.id,p.capturedPair.par,ti)}
}
func(d *desugarer)sourceCapturedLocalBind(ctx *functionContext,c sourceCapturedResults,ti info.TypeInfo){
    type pair struct{id ast.PIdnNode;local *in.LocalVar}
    aliases:=c.unzipped.aliases
    zipped:=make([]*pair,min(c.ids.Len(),aliases.Len()))
    for i:=range zipped{
        id:=c.ids.At(i)
        local,ok:=aliases.At(i).(*in.LocalVar)
        if !ok||local==nil{panic(scopedLoweringAttributionUnavailable{stage:"actual captured local alias"})}
        zipped[i]=&pair{id:id,local:local}
    }
    actual:=in.NewSourceDesugarResultVectorFromMappedResult(zipped)
    for i:=0;i<actual.Len();i++{p:=actual.At(i);d.addCapturedVar(ctx,p.id,p.local,ti)}
}
func(d *desugarer)sourceCapturedInits(c sourceCapturedResults)in.SourceDesugarResultVector[in.Stmt]{
    stmts:=make([]in.Stmt,c.pairs.Len())
    for i:=range stmts{
        p:=c.pairs.At(i)
        stmts[i]=d.singleAss(in.NewAssigneeVar(p.sub),p.par,p.par.GetInfo())
    }
    return in.NewSourceDesugarResultVectorFromMappedResult(stmts)
}
type sourceCapturedAliasEntry = struct{F0 in.Expr;F1 *in.ParameterIn}
func(d *desugarer)sourceCapturedAliasesD(c sourceCapturedResults,outerCtx *functionContext,ti info.TypeInfo)in.SourceDesugarResultVector[*sourceCapturedAliasEntry]{
    // Original captured.map(...) completes all reference callbacks
    // BEFORE separate zip against capturedPar.
    mapped:=make([]in.Expr,c.ids.Len())
    for i:=range mapped{
        v:=c.ids.At(i)
        mapped[i]=in.RefOf(d.localVarD(outerCtx,ti,v),d.meta(v,ti))
    }
    refs:=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
    pars:=c.unzipped.parameters
    pairs:=make([]*sourceCapturedAliasEntry,min(refs.Len(),pars.Len()))
    for i:=range pairs{pairs[i]=&sourceCapturedAliasEntry{F0:refs.At(i),F1:pars.At(i)}}
    return in.NewSourceDesugarResultVectorFromMappedResult(pairs)
}
func sourceCapturedAliasProjection(v in.SourceDesugarResultVector[*sourceCapturedAliasEntry])[]sourceCapturedAliasEntry{
    out:=make([]sourceCapturedAliasEntry,v.Len())
    for i:=range out{out[i]=*v.At(i)}
    return out
}
