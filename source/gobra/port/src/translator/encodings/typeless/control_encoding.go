// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/ControlEncoding.scala.
//
package typeless

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// ControlEncoding encodes the control-flow statements of the typeless translation.
type ControlEncoding struct {
	combinators.Encoding
    sourceMode bool // selected actual ControlEncoding
}

var _ combinators.Encoding = (*ControlEncoding)(nil)

func NewControlEncoding() *ControlEncoding {return newControlEncoding(false)}
func NewScopedSourceControlEncoding()*ControlEncoding{return newControlEncoding(true)}
func newControlEncoding(sourceMode bool)*ControlEncoding{
	e := &ControlEncoding{sourceMode:sourceMode}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

func (e *ControlEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := any(leafCtx).(context.Context)
	return func(s in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		switch n := s.(type) {
		case *in.MethodBody:
            if e.sourceMode&&n.ScopedSourceWriterMarked(){return scopedSourceControlMethodBody(n,ctx),true}
			m := in.Meta(n)
			body := util.FlatMap(util.CodeGlobal(blockDecls(n.Decls, ctx)...), func(util.Unit) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(ctx.Statement(n.Seqn), func(body vpr.Stmt) util.CodeWriter[vpr.Stmt] {
					return util.Map(controlStatements(n.Postprocessing, ctx), func(post []vpr.Stmt) vpr.Stmt {
						return util.Seqn(append([]vpr.Stmt{body}, post...), m.Position, m.Info, m.ErrorTrafo)
					})
				})
			})
			return util.Map(util.CodeBlock(body), func(seq *vpr.Seqn) vpr.Stmt { return seq }), true

		case *in.MethodBodySeqn:
            if e.sourceMode&&n.ScopedSourceWriterMarked(){return scopedSourceControlMethodBodySeqn(n,ctx),true}
			m := in.Meta(n)
			returnLabel := vpr.NewLabel(names.ReturnLabel, nil, m.Position, m.Info, m.ErrorTrafo)
			return util.FlatMap(util.CodeGlobal(returnLabel), func(util.Unit) util.CodeWriter[vpr.Stmt] {
				return util.Map(controlStatements(n.Stmts, ctx), func(body []vpr.Stmt) vpr.Stmt {
					return util.Seqn(append(body, returnLabel), m.Position, m.Info, m.ErrorTrafo)
				})
			}), true

		case *in.Return:
			return controlGoto(names.ReturnLabel, n), true

		case *in.Block:
            if e.sourceMode{return scopedSourceControlBlock(n,ctx),true}
			m := in.Meta(n)
			body := util.FlatMap(util.CodeGlobal(blockDecls(n.Decls, ctx)...), func(util.Unit) util.CodeWriter[vpr.Stmt] {
				return util.Map(controlStatements(n.Stmts, ctx), func(body []vpr.Stmt) vpr.Stmt {
					return util.Seqn(body, m.Position, m.Info, m.ErrorTrafo)
				})
			})
			return util.Map(util.CodeBlock(body), func(seq *vpr.Seqn) vpr.Stmt { return seq }), true

		case *in.Seqn:
            if e.sourceMode{
                // Original seqns(stmts map ctx.statement), then source
                // Writer covariance rather than an extra map.
                if n.ScopedSourceWriterMarked(){
                    stmts,known:=n.ScopedSourceWriterStmts()
                    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source ControlEncoding Seqn.stmts Vector"})}
                    writers:=sourceControlVectorMap(stmts,ctx.Statement)
                    seqns:=util.ScopedSourceControlSeqns(writers.Values())
                    return util.CodeWriter[vpr.Stmt]{Sum:seqns.Sum,Res:seqns.Res},true
                }
                seqns:=util.ScopedSourceControlSeqns(rt.Map1(n.Stmts,ctx.Statement))
                return util.CodeWriter[vpr.Stmt]{Sum:seqns.Sum,Res:seqns.Res},true
            }
			return util.Map(util.CodeSeqns(rt.Map1(n.Stmts, ctx.Statement)), func(seq *vpr.Seqn) vpr.Stmt { return seq }), true

		case *in.If:
            if e.sourceMode{return scopedSourceControlIf(n,ctx),true}
			m := in.Meta(n)
			return util.FlatMap(ctx.Expression(n.Cond), func(cond vpr.Exp) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(ctx.Statement(n.Thn), func(thn vpr.Stmt) util.CodeWriter[vpr.Stmt] {
					return util.Map(ctx.Statement(n.Els), func(els vpr.Stmt) vpr.Stmt {
						return vpr.NewIf(cond, util.ToSeq(thn), util.ToSeq(els), m.Position, m.Info, m.ErrorTrafo)
					})
				})
			}), true

		case *in.While:
            if e.sourceMode{return scopedSourceControlWhile(n,ctx),true}
			return controlWhile(n, ctx), true

		case *in.Label:
            if e.sourceMode{return scopedSourceControlLabel(n,ctx),true}
			m := in.Meta(n)
			return util.UnitWriter[util.CodeKind, vpr.Stmt](vpr.NewLabel(n.Id.GetName(), nil, m.Position, m.Info, m.ErrorTrafo)), true

		case *in.Continue:
			return controlGoto(n.EscLabel, n), true

		case *in.Break:
			return controlGoto(n.EscLabel, n), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}
}

func controlStatements(stmts []in.Stmt, ctx context.Context) util.CodeWriter[[]vpr.Stmt] {
	return util.SequenceWriters(rt.Map1(stmts, ctx.Statement))
}

func controlGoto(label string, src in.Node) util.CodeWriter[vpr.Stmt] {
	m := in.Meta(src)
	return util.UnitWriter[util.CodeKind, vpr.Stmt](vpr.NewGoto(label, m.Position, m.Info, m.ErrorTrafo))
}

func controlWhile(n *in.While, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	m := in.Meta(n)
	return util.FlatMap(util.CodeSplit(ctx.Expression(n.Cond)), func(cond util.Pair[util.CodeWriter[util.Unit], vpr.Exp]) util.CodeWriter[vpr.Stmt] {
		invWriters, invariants := unzipInvariants(n.Invs, ctx)
		return util.FlatMap(util.CodeSeqnUnit(cond.First), func(cpre vpr.Stmt) util.CodeWriter[vpr.Stmt] {
			return util.FlatMap(util.CodeSeqnUnits(invWriters), func(ipre *vpr.Seqn) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(ctx.Statement(n.Body), func(body vpr.Stmt) util.CodeWriter[vpr.Stmt] {
					pos, info, errT := m.Position, m.Info, m.ErrorTrafo
					cpost := vpr.NewIf(cond.Second, util.ToSeq(cpre), util.Nop(pos, info, errT), pos, info, errT)
					var measureWriter *util.CodeWriter[vpr.Exp]
					if n.TerminationMeasure.Defined {
						w := ctx.Assertion(n.TerminationMeasure.Value)
						measureWriter = &w
					}
					return util.Map(util.OptionWriter(measureWriter), func(measure *vpr.Exp) vpr.Stmt {
						if measure != nil {
							invariants = append(invariants, *measure)
						}
						loopBody := util.Seqn([]vpr.Stmt{body, cpost, ipre}, pos, info, errT)
						loop := vpr.NewWhile(cond.Second, invariants, loopBody, pos, info, errT)
						return util.Seqn([]vpr.Stmt{cpre, ipre, loop}, pos, info, errT)
					})
				})
			})
		})
	})
}

func blockDecls(decls []in.BlockDeclaration, ctx context.Context) []vpr.Declaration {
	return rt.Map1(decls, func(d in.BlockDeclaration) vpr.Declaration { return blockDecl(d, ctx) })
}

// blockDecl translates variables via the context and preserves label metadata.
func blockDecl(x in.BlockDeclaration, ctx context.Context) vpr.Declaration {
	switch d := x.(type) {
	case in.BodyVar:
		return ctx.Variable(d)
	case *in.LabelProxy:
		m := in.Meta(d)
		return vpr.NewLabel(d.GetName(), nil, m.Position, m.Info, m.ErrorTrafo)
	default:
		panic(rt.NewMatchError(x))
	}
}

func unzipInvariants(invs []in.Assertion, ctx context.Context) ([]util.CodeWriter[util.Unit], []vpr.Exp) {
	ws := make([]util.CodeWriter[util.Unit], 0, len(invs))
	es := make([]vpr.Exp, 0, len(invs))
	for _, inv := range invs {
		w, e := ctx.Invariant(inv)
		ws = append(ws, w)
		es = append(es, e)
	}
	return ws, es
}


// Actual selected ControlEncoding.scala While extractor and for-comprehension.
// All first-list operands are bound before metadata. Preserve the invariant
// map before unzip and its val-binding Writer map; after body demand, cpost
// and the identical ipost binding precede the optional measure Writer.
// The final wh val-binding and yield are distinct Writer maps.
func scopedSourceControlWhile(n *in.While,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    cond,invs,terminationMeasure,body:=n.Cond,n.Invs,n.TerminationMeasure,n.Body
    m:=in.Meta(n)
    pos,info,errT:=m.Position,m.Info,m.ErrorTrafo
    type splitBinding struct{
        cws util.CodeWriter[util.Unit]
        vCond vpr.Exp
        iws []util.CodeWriter[util.Unit]
        vInvs []vpr.Exp
        sourceInvs vpr.ScopedSourceControlWhileInvariants
    }
    split:=util.Map(util.CodeSplit(ctx.Expression(cond)),func(c util.Pair[util.CodeWriter[util.Unit],vpr.Exp])splitBinding{
        mapped:=make([]util.Pair[util.CodeWriter[util.Unit],vpr.Exp],len(invs))
        for i,inv:=range invs{
            w,v:=ctx.Invariant(inv)
            mapped[i]=util.Pair[util.CodeWriter[util.Unit],vpr.Exp]{First:w,Second:v}
        }
        iws:=make([]util.CodeWriter[util.Unit],len(mapped))
        vInvs:=make([]vpr.Exp,len(mapped))
        for i,pair:=range mapped{iws[i],vInvs[i]=pair.First,pair.Second}
        return splitBinding{c.First,c.Second,iws,vInvs,vpr.ScopedSourceMappedWhileInvariants(vInvs)}
    })
    return util.FlatMap(split,func(c splitBinding)util.CodeWriter[vpr.Stmt]{
        return util.FlatMap(util.ScopedSourceControlCodeSeqnUnit(c.cws),func(cpre vpr.Stmt)util.CodeWriter[vpr.Stmt]{
            return util.FlatMap(util.ScopedSourceControlCodeSeqnUnits(c.iws),func(ipre *vpr.Seqn)util.CodeWriter[vpr.Stmt]{
                type bodyBinding struct{body vpr.Stmt; cpost *vpr.If; ipost *vpr.Seqn}
                post:=util.Map(ctx.Statement(body),func(vBody vpr.Stmt)bodyBinding{
                    thn:=scopedSourceControlToSeq(cpre)
                    els:=vpr.ScopedSourceControlWhileNop(pos,info,errT)
                    cpost,known:=vpr.ScopedSourceNewControlWhilePostIf(c.vCond,thn,els,pos,info,errT)
                    if !known{cpost=vpr.NewIf(c.vCond,thn,els,pos,info,errT)}
                    return bodyBinding{vBody,cpost,ipre}
                })
                return util.FlatMap(post,func(b bodyBinding)util.CodeWriter[vpr.Stmt]{
                    var measureWriter *util.CodeWriter[vpr.Exp]
                    if terminationMeasure.Defined{
                        w:=ctx.Assertion(terminationMeasure.Value)
                        measureWriter=&w
                    }
                    type whileBinding struct{measure *vpr.Exp; wh vpr.Stmt}
                    wh:=util.Map(util.OptionWriter(measureWriter),func(measure *vpr.Exp)whileBinding{
                        retained,vInvs,known:=c.sourceInvs.AppendMeasure(c.vInvs,measure)
                        if !known{
                            vInvs=c.vInvs
                            if measure!=nil{vInvs=append(vInvs,*measure)}
                        }
                        loopBody,bodyKnown:=vpr.ScopedSourceControlWhileBodySeqn(b.body,b.cpost,b.ipost,pos,info,errT)
                        if !bodyKnown{loopBody=util.Seqn([]vpr.Stmt{b.body,b.cpost,b.ipost},pos,info,errT)}
                        loop,loopKnown:=vpr.ScopedSourceNewControlWhile(c.vCond,vInvs,loopBody,retained,pos,info,errT)
                        if !loopKnown{loop=vpr.NewWhile(c.vCond,vInvs,loopBody,pos,info,errT)}
                        outer,outerKnown:=vpr.ScopedSourceControlWhileOuterSeqn(cpre,ipre,loop,pos,info,errT)
                        if !outerKnown{outer=util.Seqn([]vpr.Stmt{cpre,ipre,loop},pos,info,errT)}
                        return whileBinding{measure,outer}
                    })
                    return util.Map(wh,func(b whileBinding)vpr.Stmt{return b.wh})
                })
            })
        })
    })
}


// Actual selected ControlEncoding.scala Block extractor: declarations and
// statements are bound before metadata. Complete all declaration translations
// before entering the global Writer generator. The final block is covariantly
// returned as a statement (no source Writer.map at this boundary).
func scopedSourceControlBlock(n *in.Block,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    decls,stmts:=n.Decls,n.Stmts
    marked:=n.ScopedSourceWriterMarked()
    var sourceDecls in.SourceDesugarResultVector[in.BlockDeclaration]
    var sourceStmts in.SourceDesugarResultVector[in.Stmt]
    if marked{
        var known bool
        sourceDecls,sourceStmts,known=n.ScopedSourceWriterVectors()
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source ControlEncoding Block Vector fields"})}
    }
    m:=in.Meta(n)
    mapDecl:=func(d in.BlockDeclaration)vpr.Declaration{return scopedSourceControlBlockDecl(d,ctx)}
    var vDecls []vpr.Declaration
    if marked{mapped:=sourceControlVectorMap(sourceDecls,mapDecl);vDecls=mapped.Values()}else{vDecls=rt.Map1(decls,mapDecl)}
    body:=util.FlatMap(util.CodeGlobal(vDecls...),func(util.Unit)util.CodeWriter[vpr.Stmt]{
        var statements util.CodeWriter[[]vpr.Stmt]
        if marked{statements=sourceControlWriterSequence(sourceStmts,ctx)}else{statements=controlStatements(stmts,ctx)}
        return util.Map(statements,func(vBody []vpr.Stmt)vpr.Stmt{
            // Actual sequence result Vector at this source yield.
            // Preserve selected constructor occurrence; unsupported
            // shapes keep their previous unbound projection.
            if seqn,known:=vpr.ScopedSourceControlBodySeqn(vBody,m.Position,m.Info,m.ErrorTrafo);known{return seqn}
            return util.Seqn(vBody,m.Position,m.Info,m.ErrorTrafo)
        })
    })
    block:=util.ScopedSourceControlCodeBlock(body)
    return util.CodeWriter[vpr.Stmt]{Sum:block.Sum,Res:block.Res}
}

// Actual selected If extractor: capture all three operands before metadata;
// expression, then branch, else branch, and the final WithSrc constructor.
func scopedSourceControlIf(n *in.If,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    cond,thn,els:=n.Cond,n.Thn,n.Els
    m:=in.Meta(n)
    return util.FlatMap(ctx.Expression(cond),func(c vpr.Exp)util.CodeWriter[vpr.Stmt]{
        return util.FlatMap(ctx.Statement(thn),func(t vpr.Stmt)util.CodeWriter[vpr.Stmt]{
            return util.Map(ctx.Statement(els),func(e vpr.Stmt)vpr.Stmt{
                // Original vu.toSeq(t), then vu.toSeq(e), then If.
                // Retain actual selected branch constructors without
                // changing original existing Seqn identity.
                thn:=scopedSourceControlToSeq(t)
                els:=scopedSourceControlToSeq(e)
                if stmt,known:=vpr.ScopedSourceNewControlIf(c,thn,els,m.Position,m.Info,m.ErrorTrafo);known{return stmt}
                return vpr.NewIf(c,thn,els,m.Position,m.Info,m.ErrorTrafo)
            })
        })
    })
}

// Actual ViperUtil.toSeq: existing Seqn returned unchanged; selected
// fixed Stmt uses fresh Vector(s), canonical empty declarations, then
// original s metadata. Other prior projections remain unbound.
func scopedSourceControlToSeq(stmt vpr.Stmt)*vpr.Seqn{
    if seqn,ok:=stmt.(*vpr.Seqn);ok{return seqn}
    if vpr.ScopedSourceControlToSeqStmtAdmitted(stmt){
        seqn,known:=vpr.ScopedSourceControlToSeqSeqn(stmt,stmt.Pos(),stmt.Info(),stmt.ErrT())
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source ViperUtil.toSeq retained singleton"})}
        return seqn
    }
    return util.ToSeq(stmt)
}

// Label extractor retains the actual proxy before metadata; its name is
// demanded only at the original Label constructor.
func scopedSourceControlLabel(n *in.Label,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    id:=n.Id
    m:=in.Meta(n)
    return util.UnitWriter[util.CodeKind,vpr.Stmt](vpr.ScopedSourceNewControlLabel(id.GetName(),m.Position,m.Info,m.ErrorTrafo))
}
