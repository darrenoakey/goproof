// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual DesugarWriter.scala seqn/blockV and selected Desugar1031–1035,
// 1615–1621,2011 statement source constructor and Writer calls.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
    "gobra-direct/util"
)
func(d *desugarer)scopedSourceSeqn(wr w[in.Stmt])w[in.Stmt]{
    initial,known:=wr.ScopedSourceStatements()
    if !known{return d.writer.Seqn(wr)}
    if initial.Len()==0{return wr}
    // Actual create(Vector.empty, w.decls, in.Seqn(w.stmts :+ w.res)(w.res.info)).
    empty:=util.SourceWriterVectorFromMappedResult[in.Stmt](ast.SourceCanonicalVector0Reference(),nil)
    decls,known:=wr.ScopedSourceDeclarations();if !known{return d.writer.Seqn(wr)}
    stmts,known:=wr.ScopedSourceStatements();if !known{return d.writer.Seqn(wr)}
    res,known:=wr.ScopedSourceResult();if !known{return d.writer.Seqn(wr)}
    appended,known:=util.SourceWriterVectorAppendOne(stmts,res);if !known{return d.writer.Seqn(wr)}
    metaRes,known:=wr.ScopedSourceResult();if !known{return d.writer.Seqn(wr)}
    seqn:=in.NewSourceWriterSeqn(in.NewSourceDesugarResultVectorFromEffects(appended),metaRes.GetInfo())
    return util.SourceWriterFromEffects(empty,decls,in.Stmt(seqn))
}
func(d *desugarer)scopedSourceBlockD(ctx *functionContext,ti info.TypeInfo,block *ast.PBlock)in.Stmt{
    nonEmpty:=block.NonEmptyStmts()
    items:=make([]w[in.Stmt],nonEmpty.Len())
    for i:=range items{items[i]=d.scopedSourceSeqn(d.stmtD(ctx,ti,nonEmpty.At(i)))}
    dStatements:=sourceLiteralDSequence(sourceLiteralDVectorFromMap(items))
    // Actual curried metadata argument before blockV field reads.
    src:=d.meta(block,ti)
    decls,dk:=dStatements.ScopedSourceDeclarations()
    stmts,sk:=dStatements.ScopedSourceStatements()
    result,rk:=dStatements.ScopedSourceResult()
    if dk&&sk&&rk{
        combined,known:=util.SourceWriterVectorConcat(stmts,result.source.SourceEffects())
        if known{return in.NewSourceWriterBlock(in.NewSourceDesugarResultVectorFromEffects(decls),in.NewSourceDesugarResultVectorFromEffects(combined),src)}
    }
    // Existing unknown native projection, no source Block marker.
    nativeStmts,nativeDecls,nativeResult:=dStatements.Run()
    return in.NewBlock(nativeDecls,append(nativeStmts,nativeResult.values()...),src)
}
