// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual ControlEncoding.scala 22–56 first-list input Vector demands.
// Viper Writer result/effect projections and MethodBody label/Seqn
// output source constructors remain separate prerequisites.
package typeless
import(
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/translator/context"
    "gobra-direct/translator/names"
    "gobra-direct/translator/util"
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)
func sourceControlVectorMap[A,B any](v in.SourceDesugarResultVector[A],f func(A)B)in.SourceDesugarResultVector[B]{
    mapped:=make([]B,v.Len())
    for i:=range mapped{mapped[i]=f(v.At(i))}
    return in.NewSourceDesugarResultVectorFromMappedResult(mapped)
}
func sourceControlWriterSequence(stmts in.SourceDesugarResultVector[in.Stmt],ctx context.Context)util.CodeWriter[[]vpr.Stmt]{
    writers:=sourceControlVectorMap(stmts,ctx.Statement)
    return util.SequenceWriters(writers.Values())
}
func scopedSourceControlBlockDecl(d in.BlockDeclaration,ctx context.Context)vpr.Declaration{
    switch v:=d.(type){
    case in.BodyVar:return ctx.Variable(v)
    case *in.LabelProxy:
        declMeta:=in.Meta(d)
        return vpr.ScopedSourceNewControlLabel(v.GetName(),declMeta.Position,declMeta.Info,declMeta.ErrorTrafo)
    default:panic(rt.NewMatchError(d))
    }
}
func scopedSourceControlMethodBody(n *in.MethodBody,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    // Original nonextractor case calls metadata before first n.decls getter.
    m:=in.Meta(n)
    decls,known:=n.ScopedSourceWriterDecls()
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source ControlEncoding MethodBody.decls Vector"})}
    vDecls:=sourceControlVectorMap(decls,func(d in.BlockDeclaration)vpr.Declaration{return scopedSourceControlBlockDecl(d,ctx)})
    body:=util.FlatMap(util.CodeGlobal(vDecls.Values()...),func(util.Unit)util.CodeWriter[vpr.Stmt]{
        seqn,known:=n.ScopedSourceWriterSeqn()
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source ControlEncoding MethodBody.seqn"})}
        return util.FlatMap(ctx.Statement(seqn),func(body vpr.Stmt)util.CodeWriter[vpr.Stmt]{
            post,known:=n.ScopedSourceWriterPost()
            if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source ControlEncoding MethodBody.postprocessing Vector"})}
            return util.Map(sourceControlWriterSequence(post,ctx),func(vPost []vpr.Stmt)vpr.Stmt{
                if seqn,known:=vpr.ScopedSourceMethodBodyInnerSeqn(body,vPost,m.Position,m.Info,m.ErrorTrafo);known{return seqn}
                return util.Seqn(append([]vpr.Stmt{body},vPost...),m.Position,m.Info,m.ErrorTrafo)
            })
        })
    })
    block:=util.ScopedSourceMethodBodyCodeBlock(body)
    return util.CodeWriter[vpr.Stmt]{Sum:block.Sum,Res:block.Res}
}
func scopedSourceControlMethodBodySeqn(n *in.MethodBodySeqn,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    m:=in.Meta(n)
    // Original returnLabel uses Vector.empty, not Block label Seq.empty.
    returnLabel:=vpr.ScopedSourceNewMethodReturnLabel(names.ReturnLabel,m.Position,m.Info,m.ErrorTrafo)
    return util.FlatMap(util.CodeGlobal(returnLabel),func(util.Unit)util.CodeWriter[vpr.Stmt]{
        stmts,known:=n.ScopedSourceWriterStmts()
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source ControlEncoding MethodBodySeqn.stmts Vector"})}
        return util.Map(sourceControlWriterSequence(stmts,ctx),func(body []vpr.Stmt)vpr.Stmt{
            if seqn,known:=vpr.ScopedSourceMethodBodyReturnSeqn(body,returnLabel,m.Position,m.Info,m.ErrorTrafo);known{return seqn}
            return util.Seqn(append(body,returnLabel),m.Position,m.Info,m.ErrorTrafo)
        })
    })
}
