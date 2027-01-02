// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// OutlineEncoding.scala38–48 actual source Writer binds and final
// retained arguments, no native slice source occurrence inference.
package typeless
import(
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/translator/context"
    "gobra-direct/translator/library/outlines"
    "gobra-direct/translator/util"
    gobrautil "gobra-direct/util"
    "gobra-direct/viper/deps/sourcewritervec"
    vpr "gobra-direct/viper/silver"
)
func sourceOutlineEncodingMap[A,B any](v in.SourceDesugarResultVector[A],f func(A)B)in.SourceDesugarResultVector[B]{
    mapped,known:=sourcewritervec.Map(v.SourceEffects(),func(a A)(B,bool){return f(a),true})
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source Outline input Vector.map"})}
    return in.NewSourceDesugarResultVectorFromEffects(mapped)
}
func(e *OutlineEncoding)sourceOutlineLowerOuter(n *in.Outline,f in.SourceOutlineFields,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    m:=in.Meta(n)
    pres:=util.ScopedSourceSequenceWriters(sourceOutlineEncodingMap(f.Pres,ctx.Precondition))
    outline:=util.FlatMap(pres,func(pre in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[vpr.Stmt]{
        posts:=util.ScopedSourceSequenceWriters(sourceOutlineEncodingMap(f.Posts,ctx.Postcondition))
        return util.FlatMap(posts,func(post in.SourceDesugarResultVector[vpr.Exp])util.MemberWriter[vpr.Stmt]{
            measures:=util.ScopedSourceSequenceWriters(sourceOutlineEncodingMap(f.Termination,func(m in.TerminationMeasure)util.MemberWriter[vpr.Exp]{
                return util.MemberPure(ctx.Assertion(m))
            }))
            type binding struct{
                measures in.SourceDesugarResultVector[vpr.Exp]
                annotations in.SourceDesugarResultVector[*gobrautil.BackendAnnotation]
            }
            bound:=util.Map(measures,func(measure in.SourceDesugarResultVector[vpr.Exp])*binding{
                // Actual val annotations reads the retained vector, no map.
                return &binding{measure,f.Annotations}
            })
            return util.FlatMap(bound,func(b *binding)util.MemberWriter[vpr.Stmt]{
                body:=util.ScopedSourceOutlineMemberBlock(ctx.Statement(n.Body))
                return util.Map(body,func(seq *vpr.Seqn)vpr.Stmt{
                    owner,ok:=e.outlines.(*outlines.OutlinesImpl)
                    if !ok||owner==nil{panic(in.ScopedLookupTableUnavailable{Stage:"actual source Outline owner"})}
                    // Original late name then pres++measures, posts,
                    // actual annotations, body and trusted.
                    name:=n.Name
                    merged,known:=sourcewritervec.Concat(pre.SourceEffects(),b.measures.SourceEffects())
                    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source Outline pres ++ measures"})}
                    trusted:=n.Trusted
                    result,known:=owner.ScopedSourceOutlineLower(name,merged,post.SourceEffects(),b.annotations.SourceEffects(),seq,trusted,m.Position,m.Info,m.ErrorTrafo)
                    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual lower OutlinesImpl source member/call"})}
                    return result
                })
            })
        })
    })
    return util.CodeFromMember(outline)
}
