// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/OutlineEncoding.scala.
//
package typeless

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/library/outlines"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// OutlineEncoding encodes outline statements and owns the outline member generator.
type OutlineEncoding struct {
	combinators.Encoding
	outlines outlines.Outlines
    sourceMode bool
}

var _ combinators.Encoding = (*OutlineEncoding)(nil)

// NewOutlineEncoding creates an OutlineEncoding with a fresh outline generator.
func NewOutlineEncoding() *OutlineEncoding{return newOutlineEncoding(false)}
func NewScopedSourceOutlineEncoding()*OutlineEncoding{return newOutlineEncoding(true)}
func newOutlineEncoding(sourceMode bool)*OutlineEncoding{
	e := &OutlineEncoding{outlines: outlines.NewOutlinesImpl(),sourceMode:sourceMode}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// Finalize forwards the generated outline members to addMemberFn.
func (e *OutlineEncoding) Finalize(addMemberFn func(vpr.Member)) {
	e.outlines.Finalize(addMemberFn)
}

// Statement encodes an outline as a Viper member-level block built from its
// preconditions, postconditions, termination measures and body. The binds follow the
// Scala for-comprehension order: pres, posts, measures, annotations, body.
func (e *OutlineEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	return func(s in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		n, ok := s.(*in.Outline)
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		ctx := any(leafCtx).(context.Context)
        if e.sourceMode{return e.scopedSourceOutlineOuter(n,ctx),true}
        meta := in.Meta(n)
		pres := util.SequenceWriters(mapSeq(n.Pres, ctx.Precondition))
		outline := util.FlatMap(pres, func(pre []vpr.Exp) util.MemberWriter[vpr.Stmt] {
			posts := util.SequenceWriters(mapSeq(n.Posts, ctx.Postcondition))
			return util.FlatMap(posts, func(post []vpr.Exp) util.MemberWriter[vpr.Stmt] {
				measures := util.SequenceWriters(mapSeq(n.TerminationMeasures, func(m in.TerminationMeasure) util.MemberWriter[vpr.Exp] {
					return util.MemberPure(ctx.Assertion(m))
				}))
				return util.FlatMap(measures, func(measure []vpr.Exp) util.MemberWriter[vpr.Stmt] {
					annotations := mapSeq(n.BackendAnnotations, func(a *gobrautil.BackendAnnotation) gobrautil.BackendAnnotation { return *a })
					body := util.MemberBlock(ctx.Statement(n.Body))
					return util.Map(body, func(seq *vpr.Seqn) vpr.Stmt {
						return e.outlines.Outline(n.Name, append(pre, measure...), post, annotations,
							seq, n.Trusted, meta.Position, meta.Info, meta.ErrorTrafo)
					})
				})
			})
		})
		return util.CodeFromMember(outline), true
	}
}

// mapSeq applies f to each element in order, as Scala `xs map f`.
func mapSeq[A, B any](xs []A, f func(A) B) []B {
	out := make([]B, 0, len(xs))
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}


// Original OutlineEncoding.scala: retained annotation pointer occurrences,
// not early value copies. This is a projected vector carrier, not a claim
// of native slice or JVM Vector identity. No annotation elements are read
// before the actual OutlinesImpl argument boundary.
type scopedOutlineMeasureBinding struct{
    measures []vpr.Exp
    annotations []*gobrautil.BackendAnnotation
}

func(e *OutlineEncoding)scopedSourceOutlineOuter(n *in.Outline,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    if n.ScopedSourceOutlineFieldsMarked(){
        f,known:=n.ScopedSourceOutlineFields();if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source Outline field owner"})}
        return e.sourceOutlineLowerOuter(n,f,ctx)
    }
    m:=in.Meta(n)
    pres:=util.SequenceWriters(mapSeq(n.Pres,ctx.Precondition))
    outline:=util.FlatMap(pres,func(pre []vpr.Exp)util.MemberWriter[vpr.Stmt]{
        posts:=util.SequenceWriters(mapSeq(n.Posts,ctx.Postcondition))
        return util.FlatMap(posts,func(post []vpr.Exp)util.MemberWriter[vpr.Stmt]{
            measures:=util.SequenceWriters(mapSeq(n.TerminationMeasures,func(m in.TerminationMeasure)util.MemberWriter[vpr.Exp]{
                return util.MemberPure(ctx.Assertion(m))
            }))
            bound:=util.Map(measures,func(measure []vpr.Exp)scopedOutlineMeasureBinding{
                return scopedOutlineMeasureBinding{measure,n.BackendAnnotations}
            })
            return util.FlatMap(bound,func(b scopedOutlineMeasureBinding)util.MemberWriter[vpr.Stmt]{
                body:=util.ScopedSourceOutlineMemberBlock(ctx.Statement(n.Body))
                return util.Map(body,func(seq *vpr.Seqn)vpr.Stmt{
                    // Retain the actual original argument order, including
                    // late name/trusted demand and pres ++ measures projection.
                    // No bare native append may mutate an existing pres carrier.
                    name:=n.Name
                    merged:=append(append([]vpr.Exp(nil),pre...),b.measures...)
                    trusted:=n.Trusted
                    return e.scopedSourceOutline(name,merged,post,b.annotations,seq,trusted,m.Position,m.Info,m.ErrorTrafo)
                })
            })
        })
    })
    return util.CodeFromMember(outline)
}

// The actual Outline ABI calls its retained OutlinesImpl owner only after
// the arguments above. Its first source demand, bodyFree, now uses the
// bounded original traversal and Set producer. Precondition and postcondition
// freeVariables use the same retained LocalVar domain, then bounded
// writtenVars and exact argument/result Set operations. Refuse unsupported
// families or remaining actual body/contract rewrite operations. Only
// the bounded trusted empty-annotation RHS can construct a real Method.
func(e *OutlineEncoding)scopedSourceOutline(name string,pres []vpr.Exp,posts []vpr.Exp,annotations []*gobrautil.BackendAnnotation,body vpr.Stmt,trusted bool,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)vpr.Stmt{
    owner,ok:=e.outlines.(*outlines.OutlinesImpl)
    if !ok||owner==nil{panic(in.ScopedLookupTableUnavailable{Stage:"source Outline owner"})}
    domain,bodyFree,known:=owner.ScopedSourceBodyFree(body)
    if !known{
        panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl.undeclLocalVarsGobraCopy.toSet"})
    }
    preFree,known:=owner.ScopedSourcePreFree(domain,pres)
    if !known{
        panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl.preFree Expressions.freeVariables"})
    }
    postFree,known:=owner.ScopedSourcePostFree(domain,posts)
    if !known{
        panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl.postFree Expressions.freeVariables"})
    }
    modified,known:=owner.ScopedSourceModified(domain,body)
    if !known{
        panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl.body.writtenVars.toSet"})
    }
    arguments,results,known:=owner.ScopedSourceArgumentsResults(bodyFree,preFree,postFree,modified)
    if !known{
        panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl argument/results Set diff/intersect"})
    }
    prefix,known:=owner.ScopedSourcePrepareGeneratedMember(domain,arguments,results,trusted)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl generatedMembers formals/returns"})}
    if prefix.NeedsBodyTransform(){
        if !owner.ScopedSourceBodyTransformPrefix(&prefix,body){
            panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl body.transform LabelledOld to Old"})
        }
        if !owner.ScopedSourceFinishActualBody(&prefix){
            panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl prelude ++ (tb +: ending) and scoped declarations"})
        }
    }
    hasPres,rootBinder,known:=owner.ScopedSourceActualPresPrefix(&prefix,pres)
    if !known{
        if rootBinder{panic(in.ScopedLookupTableUnavailable{Stage:"source Sanitizer calculateContext binder prefix"})}
        panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl actualPres instantiateVariables prefix"})
    }
    if rootBinder{panic(in.ScopedLookupTableUnavailable{Stage:"source Sanitizer binder strategy traversal after calculateContext"})}
    if hasPres{panic(in.ScopedLookupTableUnavailable{Stage:"source Sanitizer replaceFreeVariablesInExpression rewrite strategy"})}
    if !owner.ScopedSourceActualPosts(&prefix,posts)||!prefix.ContractsComplete(){
        panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl actualPosts transform/subst"})
    }
    if trusted{
        result,known:=owner.ScopedSourceFinishTrustedEmptyAnnotations(name,annotations,&prefix,pos,info,errT)
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl VprInfo.attachAnnotations or trusted member boundary"})}
        return result
    }
    result,known:=owner.ScopedSourceFinishNontrustedEmptyAnnotations(name,annotations,&prefix,pos,info,errT)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source OutlinesImpl VprInfo.attachAnnotations or nontrusted Method labels boundary"})}
    return result
}
