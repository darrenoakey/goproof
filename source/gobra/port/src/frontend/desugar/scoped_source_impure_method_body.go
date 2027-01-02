// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected nonclosure function and impure method body source
// Desugar.scala718–722,917–921. Source alias Option flatten, ordered
// Vector concatenations, Initialization map and direct body constructor.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/util"
)
type sourceBodyVector[A any]struct{
    source in.SourceDesugarResultVector[A]
    native []A
    known bool
}
func sourceBodyKnown[A any](source in.SourceDesugarResultVector[A])sourceBodyVector[A]{
    return sourceBodyVector[A]{source:source,known:true}
}
func sourceBodyLiteral[A any](values []A)sourceBodyVector[A]{
    return sourceBodyKnown(in.NewSourceDesugarResultVectorFromMappedResult(values))
}
func(v sourceBodyVector[A])values()[]A{
    if v.known{return v.source.Values()}
    return v.native
}
func(v sourceBodyVector[A])size()int{
    if v.known{return v.source.Len()}
    return len(v.native)
}
func(v sourceBodyVector[A])at(i int)A{
    if v.known{return v.source.At(i)}
    return v.native[i]
}
// Apply each original ++ separately. If an unsupported source concat
// is encountered, carry only its native ordered projection, never
// promote it back into a source identity at a later constructor.
func sourceBodyConcat[A any](a,b sourceBodyVector[A])sourceBodyVector[A]{
    if a.known&&b.known{
        if v,known:=util.SourceWriterVectorConcat(a.source.SourceEffects(),b.source.SourceEffects());known{
            return sourceBodyKnown(in.NewSourceDesugarResultVectorFromEffects(v))
        }
    }
    return sourceBodyVector[A]{native:append(append([]A(nil),a.values()...),b.values()...)}
}
func sourceBodyMap[A,B any](v sourceBodyVector[A],f func(A)B)sourceBodyVector[B]{
    out:=make([]B,v.size())
    for i:=range out{out[i]=f(v.at(i))}
    if v.known{return sourceBodyLiteral(out)}
    return sourceBodyVector[B]{native:out}
}
// Actual source Vector of LocalVar references is covariant at the
// MethodBody BlockDeclaration field. This one view stores those same
// LocalVar refs throughout, rather than recreating a second Vector
// when the constructor consumes the wider declared element type.
func sourceBodyAliasFlatten(aliases in.SourceDesugarResultVector[ast.SourceAstOption[*in.LocalVar]])sourceBodyVector[in.BlockDeclaration]{
    var out []in.BlockDeclaration
    for i:=0;i<aliases.Len();i++{
        a:=aliases.At(i)
        if !a.IsEmpty(){out=append(out,a.Get())}
    }
    return sourceBodyLiteral(out)
}
func sourceBodyReceiverAlias(pair *sourceInParamPair)sourceBodyVector[in.BlockDeclaration]{
    if pair.sub.IsEmpty(){return sourceBodyLiteral[in.BlockDeclaration](nil)}
    return sourceBodyLiteral([]in.BlockDeclaration{pair.sub.Get()})
}
// The actual body case has captured s. The first two alias getters are
// delayed so original ++ order is retained for method (receiver then
// args) and nonclosure function (args then captured-empty).
func(d *desugarer)scopedSourceImpureMethodBody(ctx *functionContext,s *ast.PBlock,
    firstAliases,secondAliases func()sourceBodyVector[in.BlockDeclaration],
    returns in.SourceDesugarResultVector[ast.SourceAstOption[*in.LocalVar]],
    firstInits,secondInits,post in.SourceDesugarResultVector[in.Stmt],fsrc sourceMeta,
)*in.MethodBody{
    vars:=sourceBodyConcat(firstAliases(),secondAliases())
    vars=sourceBodyConcat(vars,sourceBodyAliasFlatten(returns))
    var critical sourceBodyVector[in.BlockDeclaration]
    if d.containsCriticalRegion(s){
        critical=sourceBodyLiteral([]in.BlockDeclaration{d.openInvsVar()})
    }else{critical=sourceBodyLiteral[in.BlockDeclaration](nil)}
    vars=sourceBodyConcat(vars,critical)
    // Original whole vars.map before body Vector concatenations.
    varsInit:=sourceBodyMap(vars,func(decl in.BlockDeclaration)in.Stmt{
        v,ok:=decl.(*in.LocalVar)
        if !ok||v==nil{panic(scopedLoweringAttributionUnavailable{stage:"actual MethodBody alias LocalVar"})}
        return in.NewInitialization(v,v.GetInfo())
    })
    body:=sourceBodyConcat(varsInit,sourceBodyKnown(firstInits))
    body=sourceBodyConcat(body,sourceBodyKnown(secondInits))
    block:=d.blockD(ctx,d.info,s)
    body=sourceBodyConcat(body,sourceBodyLiteral([]in.Stmt{block}))
    if vars.known&&body.known{
        seqn:=in.NewSourceWriterMethodBodySeqn(body.source,fsrc)
        return in.NewSourceWriterMethodBody(vars.source,seqn,post,fsrc)
    }
    // Wider concat was held: no source MethodBody witness, no repeated
    // containsCriticalRegion/openInvsVar/blockD or alias callbacks.
    return in.NewMethodBody(vars.values(),in.NewMethodBodySeqn(body.values(),fsrc),post.Values(),fsrc)
}
