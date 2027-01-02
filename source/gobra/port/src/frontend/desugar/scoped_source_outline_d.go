// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Desugar.scala1929–1964 actual selected Outline source vectors.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
    "gobra-direct/util"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourceOutlineMap[A,B any](vec sourcewritervec.SourceWriterEffectVector[A],f func(A)B)sourcewritervec.SourceWriterEffectVector[B]{
    out,known:=sourcewritervec.Map(vec,func(a A)(B,bool){return f(a),true})
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual Outline source Vector.map"})}
    return out
}
func sourceOutlineFilter[A any](vec sourcewritervec.SourceWriterEffectVector[A],keep func(A)bool)sourcewritervec.SourceWriterEffectVector[A]{
    var kept []A
    for i:=0;i<vec.Len();i++{v:=vec.At(i);if keep(v){kept=append(kept,v)}}
    if vec.Len()<=32&&len(kept)==vec.Len(){return vec}
    return util.SourceWriterVectorFromMappedResult(ast.SourceCanonicalVector0Reference(),kept)
}
func(d *desugarer)sourceOutlineD(ctx *functionContext,ti info.TypeInfo,n *ast.POutline,src sourceMeta,name string)w[in.Stmt]{
    pres:=d.sourceSpecificationsD(ctx,ti,n.Spec.SourcePresExpressions())
    posts:=d.sourceSpecificationsD(ctx,ti,n.Spec.SourcePostsExpressions())
    measures:=d.sourceTerminationMeasuresD(ctx,ti,n.Spec.TerminationMeasures)
    annotations:=d.sourceBackendAnnotations(n.Spec.BackendAnnotations)
    f:=in.SourceOutlineFields{Pres:pres,Posts:posts,Termination:measures,Annotations:annotations}
    if !n.Spec.IsTrusted{
        body:=d.scopedSourceSeqn(d.stmtD(ctx,ti,n.Body))
        return mapW(body,func(b in.Stmt)in.Stmt{return in.NewSourceOutline(name,f,b,false,src)})
    }
    a:=d.scopedAttribution
    owner:=a.owner(ti)
    lower:=func(id ast.PIdnNode)*in.LocalVar{return d.localVarContextFreeD(id,ti)}
    declared:=sourceOutlineMap(owner.ScopedFreeDeclaredSourceIn(a.scope,n),lower)
    arguments:=sourceOutlineMap(owner.ScopedFreeVariablesSourceIn(a.scope,n),lower)
    allModified:=sourceOutlineMap(owner.ScopedFreeModifiedSourceIn(a.scope,n),lower)
    modified:=sourceOutlineFilter(allModified,func(l *in.LocalVar)bool{return l.Typ.GetAddressability().IsExclusive()})
    // Actual full filter before any argumentsCopy constructor.
    copies:=sourceOutlineMap(arguments,func(v *in.LocalVar)*in.LocalVar{return in.NewLocalVar(v.Id+"$copy",v.Typ,src)})
    declarations,known:=sourcewritervec.CovariantView[*in.LocalVar,in.BlockDeclaration](copies);if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual Outline copied arguments covariance"})}
    type pair struct{left,right *in.LocalVar}
    zipped:=make([]*pair,min(copies.Len(),arguments.Len()))
    for i:=range zipped{zipped[i]=&pair{copies.At(i),arguments.At(i)}}
    pairs:=util.SourceWriterVectorFromMappedResult(ast.SourceCanonicalVector0Reference(),zipped)
    init:=sourceOutlineMap(pairs,func(p *pair)in.Stmt{return in.NewSingleAss(in.NewAssigneeVar(p.left),p.right,src)})
    writes:=sourceOutlineMap(modified,func(l *in.LocalVar)in.Stmt{return in.NewSingleAss(in.NewAssigneeVar(l),in.NewDfltVal(l.Typ,src),src)})
    stmts,known:=sourcewritervec.Concat(init,writes);if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual Outline dummy body statement concat"})}
    dummy:=in.NewSourceWriterBlock(in.NewSourceDesugarResultVectorFromEffects(declarations),in.NewSourceDesugarResultVectorFromEffects(stmts),src)
    // Actual declare(declared:_*) receives covariant source Vector;
    // xs.toVector returns this same Vector, with canonical statements.
    decls,known:=sourcewritervec.CovariantView[*in.LocalVar,in.BlockDeclaration](declared);if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual Outline declared covariance"})}
    empty:=util.SourceWriterVectorFromMappedResult[in.Stmt](ast.SourceCanonicalVector0Reference(),nil)
    declarationWriter:=util.SourceWriterFromEffects(empty,decls,struct{}{})
    return mapW(declarationWriter,func(_ struct{})in.Stmt{return in.NewSourceOutline(name,f,dummy,true,src)})
}
