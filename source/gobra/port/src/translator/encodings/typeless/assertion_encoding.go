// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/AssertionEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The hooks take combinators.Context, as TypeEncoding declares them; the translation of subterms uses
//     the full translator context behind it. As upstream, the hooks do not fall back to the super
//     implementation.
//   - Scala `withSrc(vpr.X(a), n)` is vpr.NewX(a, pos, info, errT) with the metadata of n.
//   - renameVar is Scala `Node.replace(Map(v -> n))` for a single local variable.
package typeless

import (
    "math/big"
	"fmt"
	"reflect"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/frontend"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// AssertionEncoding encodes boolean and relational expressions, assertions, and assertion statements.
type AssertionEncoding struct {
	combinators.Encoding
	config *frontend.Config
    sourceMode bool // actual selected AssertionEncoding owner
}

var _ combinators.Encoding = (*AssertionEncoding)(nil)

// NewAssertionEncoding mirrors `new AssertionEncoding(config)`.
func NewAssertionEncoding(config *frontend.Config) *AssertionEncoding{return newAssertionEncoding(config,false)}
func NewScopedSourceAssertionEncoding(config *frontend.Config)*AssertionEncoding{return newAssertionEncoding(config,true)}
func newAssertionEncoding(config *frontend.Config,sourceMode bool)*AssertionEncoding{
	e := &AssertionEncoding{config: config,sourceMode:sourceMode}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// assertionContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func assertionContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("assertion encoding applied to an incomplete translator context")
	}
	return ctx
}

// assertionMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func assertionMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// unaryExp is Scala `for { v <- w } yield withSrc(build(v), n)`.
func unaryExp[T vpr.Exp](
	build func(vpr.Exp, vpr.Position, vpr.Info, vpr.ErrorTrafo) T,
	w util.CodeWriter[vpr.Exp],
	n in.Node,
) util.CodeWriter[vpr.Exp] {
	return util.Map(w, func(v vpr.Exp) vpr.Exp {
		pos, info, errT := assertionMeta(n)
		return build(v, pos, info, errT)
	})
}

// binaryExp is Scala `for { vl <- l; vr <- r } yield withSrc(build(vl, vr), n)`.
func binaryExp[T vpr.Exp](
	build func(vpr.Exp, vpr.Exp, vpr.Position, vpr.Info, vpr.ErrorTrafo) T,
	l util.CodeWriter[vpr.Exp],
	r func() util.CodeWriter[vpr.Exp],
	n in.Node,
) util.CodeWriter[vpr.Exp] {
	return util.FlatMap(l, func(vl vpr.Exp) util.CodeWriter[vpr.Exp] {
		return util.Map(r(), func(vr vpr.Exp) vpr.Exp {
			pos, info, errT := assertionMeta(n)
			return build(vl, vr, pos, info, errT)
		})
	})
}

// Expression encodes boolean connectives, quantifiers, old and let expressions, and relational expressions.
func (e *AssertionEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	type expWriter = util.CodeWriter[vpr.Exp]

	ctx := assertionContext(leafCtx)
	return func(x in.Expr) (expWriter, bool) {
		switch n := x.(type) {
		case *in.Old:
			return unaryExp(vpr.NewOld, ctx.Expression(n.Operand), n), true

		case *in.LabeledOld:
            if e.sourceMode{return scopedSourceLabeledOld(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.Map(ctx.Expression(n.Operand), func(o vpr.Exp) vpr.Exp {
				return vpr.NewLabelledOld(o, n.Label.Name, pos, info, errT)
			}), true

		case *in.Negation:
			return unaryExp(vpr.NewNot, ctx.Expression(n.Operand), n), true

		case *in.And:
            if e.sourceMode{
                // Source extractor captures both operands before
                // the first actual child Writer demand.
                left,right:=n.Left,n.Right
                return binaryExp(vpr.NewAnd,ctx.Expression(left),func()expWriter{
                    return ctx.Expression(right)
                },n),true
            }
			return binaryExp(vpr.NewAnd, ctx.Expression(n.Left), func() expWriter {
				return ctx.Expression(n.Right)
			}, n), true

		case *in.Or:
            if e.sourceMode{
                // Source extractor captures both operands before
                // the first actual child Writer demand.
                left,right:=n.Left,n.Right
                return binaryExp(vpr.NewOr,ctx.Expression(left),func()expWriter{
                    return ctx.Expression(right)
                },n),true
            }
			return binaryExp(vpr.NewOr, ctx.Expression(n.Left), func() expWriter {
				return ctx.Expression(n.Right)
			}, n), true

		case *in.Conditional:
            if e.sourceMode{return scopedSourceConditional(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.FlatMap(ctx.Expression(n.Cond), func(vcond vpr.Exp) expWriter {
				return util.FlatMap(ctx.Expression(n.Thn), func(vthn vpr.Exp) expWriter {
					return util.Map(ctx.Expression(n.Els), func(vels vpr.Exp) vpr.Exp {
						return vpr.NewCondExp(vcond, vthn, vels, pos, info, errT)
					})
				})
			}), true

		case *in.PureForall:
            if e.sourceMode{return scopedSourcePureForall(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.Map(quantifier(n.Vars, n.Triggers, n.Body, ctx), func(q quantifierResult) vpr.Exp {
				newForall := vpr.NewForall(q.vars, q.triggers, q.body, pos, info, errT).AutoTrigger()
				requireValidTriggers(newForall.Check())
				return newForall
			}), true

		case *in.Exists:
            if e.sourceMode{return scopedSourceExists(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.Map(quantifier(n.Vars, n.Triggers, n.Body, ctx), func(q quantifierResult) vpr.Exp {
				newExists := vpr.NewExists(q.vars, q.triggers, q.body, pos, info, errT).AutoTrigger()
				requireValidTriggers(newExists.Check())
				return newExists
			}), true

		case *in.PureLet:
            if e.sourceMode{return scopedSourcePureLet(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.FlatMap(ctx.Expression(n.In), func(exp vpr.Exp) expWriter {
				l := ctx.Variable(n.Left)
				return util.Map(ctx.Expression(n.Right), func(r vpr.Exp) vpr.Exp {
					return vpr.NewLet(l, r, exp, pos, info, errT)
				})
			}), true

		case *in.Asserting:
            if e.sourceMode{return scopedSourceAsserting(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.FlatMap(ctx.Assertion(n.Assertion), func(a vpr.Exp) expWriter {
				// `pure` folds any auxiliary (pure) code emitted while encoding the body
				// into the body expression itself, keeping it inside the `vpr.Asserting`
				// node so that `e2` is sequenced *after* `e1`. In practice, this is
				// a defensive strategy (mirroring `unfolding`'s encoding) that is
				// not strictly necessary at the moment.
				return util.Map(util.CodePure(ctx.Expression(n.In)), func(body vpr.Exp) vpr.Exp {
					return vpr.NewAsserting(a, body, pos, info, errT)
				})
			}), true

		// When hyperMode is disabled, the definitions of relational operators become trivial for a single execution
		case *in.Low:
			if !e.config.HyperMode {
				// in a single execution, every expression is trivially low
				return trivially(n), true
			}
			return ctx.Low(n.Exp, n), true

		case *in.LowContext:
			if !e.config.HyperMode {
				return trivially(n), true
			}
			pos, info, errT := assertionMeta(n)
			return util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewSIFLowEventExp(pos, info, errT))), true

		case *in.Rel:
			if !e.config.HyperMode {
				// TODO: in the future, allow reading values in execution 0
				gobrautil.Violation(fmt.Sprintf("rel expressions are only supported in hyper mode, but got %s", n.String()))
			}
            if e.sourceMode{return scopedSourceRel(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.FlatMap(ctx.Expression(n.Exp), func(ve vpr.Exp) expWriter {
				return util.Map(ctx.Expression(n.Lit), func(vi vpr.Exp) vpr.Exp {
					return vpr.NewSIFRelExp(ve, rt.As[*vpr.IntLit](vi), pos, info, errT)
				})
			}), true
		}
		return expWriter{}, false
	}
}

// Actual selected nonquantified expression source metadata demands.
// AssertionEncoding.scala28,35–39,73–82,94–97. Capture extractor
// fields before child evaluation; type-pattern Asserting reads its
// actual fields at the respective original generator demand.
func scopedSourceLabeledOld(n *in.LabeledOld,ctx context.Context)util.CodeWriter[vpr.Exp]{
    label,operand:=n.Label,n.Operand
    return util.Map(ctx.Expression(operand),func(o vpr.Exp)vpr.Exp{
        labelName:=label.Name // final constructor first-list operand
        return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.LabelledOld{
            return vpr.NewLabelledOld(o,labelName,pos,info,errT)
        },n)
    })
}
func scopedSourceConditional(n *in.Conditional,ctx context.Context)util.CodeWriter[vpr.Exp]{
    cond,thn,els:=n.Cond,n.Thn,n.Els
    return util.FlatMap(ctx.Expression(cond),func(vcond vpr.Exp)util.CodeWriter[vpr.Exp]{
        return util.FlatMap(ctx.Expression(thn),func(vthn vpr.Exp)util.CodeWriter[vpr.Exp]{
            return util.Map(ctx.Expression(els),func(vels vpr.Exp)vpr.Exp{
                return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.CondExp{
                    return vpr.NewCondExp(vcond,vthn,vels,pos,info,errT)
                },n)
            })
        })
    })
}
func scopedSourceAsserting(as *in.Asserting,ctx context.Context)util.CodeWriter[vpr.Exp]{
    return util.FlatMap(ctx.Assertion(as.Assertion),func(a vpr.Exp)util.CodeWriter[vpr.Exp]{
        // Original CodeLevel.pure for the body only; CodeSum.asExpr
        // declares its Context parameter unused in the pinned source.
        return util.Map(util.CodePure(ctx.Expression(as.In)),func(body vpr.Exp)vpr.Exp{
            return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.Asserting{
                return vpr.NewAsserting(a,body,pos,info,errT)
            },as)
        })
    })
}
func scopedSourceRel(n *in.Rel,ctx context.Context)util.CodeWriter[vpr.Exp]{
    exp,lit:=n.Exp,n.Lit
    return util.FlatMap(ctx.Expression(exp),func(ve vpr.Exp)util.CodeWriter[vpr.Exp]{
        return util.Map(ctx.Expression(lit),func(vi vpr.Exp)vpr.Exp{
            i:=rt.As[*vpr.IntLit](vi) // first-list cast before withSrc
            return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.SIFRelExp{
                return vpr.NewSIFRelExp(ve,i,pos,info,errT)
            },n)
        })
    })
}

// trivially is Scala `unit(withSrc(vpr.TrueLit(), n))`.
func trivially(n in.Node) util.CodeWriter[vpr.Exp] {
	pos, info, errT := assertionMeta(n)
	return util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewTrueLit(pos, info, errT)))
}

// Actual selected AssertionEncoding.scala41–59 pure quantifiers.
// Extractor operands precede metadata; quantifier's existing variable,
// trigger and body generator order is retained. The actual AutoTrigger
// call belongs in the newForall/newExists val-binding map; check belongs
// in a separate final yield map. The actual marked lower source
// occurrence uses its qualified original lazy operations; unresolved
// selected input refuses rather than ordinary fallback/counter retry.
func scopedSourcePureForall(n *in.PureForall,ctx context.Context)util.CodeWriter[vpr.Exp]{
    vars,triggers,body:=n.Vars,n.Triggers,n.Body
    var retained in.SourceInternalQuantifierFields
    marked:=n.ScopedSourceQuantifierMarked()
    if marked{
        var known bool
        retained,known=n.ScopedSourceQuantifierFields()
        if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
    }
    pos,info,errT:=assertionMeta(n)
    type binding struct{q scopedSourceQuantifierResult; result *vpr.Forall}
    var writer util.CodeWriter[scopedSourceQuantifierResult]
    if marked{writer=scopedSourceQuantifierRetained(retained,body,ctx)}else{writer=scopedSourceQuantifier(vars,triggers,body,ctx)}
    generated:=util.Map(writer,func(q scopedSourceQuantifierResult)binding{
        actual:=vpr.ScopedSourceNewQuantifierForall(q.vars,q.triggers,q.body,pos,info,errT,q.sourceVars,q.sourceTriggers)
        if marked{
            selected,known:=vpr.ScopedSourceLowerQuantifierAutoTrigger(actual)
            if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
            result,ok:=selected.(*vpr.Forall);if !ok{panic(scopedSourceQuantifierVectorUnavailable{})}
            return binding{q,result}
        }
        return binding{q,actual.AutoTrigger()}
    })
    return util.Map(generated,func(b binding)vpr.Exp{
        if marked{
            first,known:=vpr.ScopedSourceLowerQuantifierCheckHead(b.result)
            if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
            if first!=nil{gobrautil.Violation(fmt.Sprintf("invalid trigger pattern (%s)",first.ReadableMessage()))}
            return b.result
        }
        requireValidTriggers(b.result.Check())
        return b.result
    })
}
func scopedSourceExists(n *in.Exists,ctx context.Context)util.CodeWriter[vpr.Exp]{
    vars,triggers,body:=n.Vars,n.Triggers,n.Body
    var retained in.SourceInternalQuantifierFields
    marked:=n.ScopedSourceQuantifierMarked()
    if marked{
        var known bool
        retained,known=n.ScopedSourceQuantifierFields()
        if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
    }
    pos,info,errT:=assertionMeta(n)
    type binding struct{q scopedSourceQuantifierResult; result *vpr.Exists}
    var writer util.CodeWriter[scopedSourceQuantifierResult]
    if marked{writer=scopedSourceQuantifierRetained(retained,body,ctx)}else{writer=scopedSourceQuantifier(vars,triggers,body,ctx)}
    generated:=util.Map(writer,func(q scopedSourceQuantifierResult)binding{
        actual:=vpr.ScopedSourceNewQuantifierExists(q.vars,q.triggers,q.body,pos,info,errT,q.sourceVars,q.sourceTriggers)
        if marked{
            selected,known:=vpr.ScopedSourceLowerQuantifierAutoTrigger(actual)
            if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
            result,ok:=selected.(*vpr.Exists);if !ok{panic(scopedSourceQuantifierVectorUnavailable{})}
            return binding{q,result}
        }
        return binding{q,actual.AutoTrigger()}
    })
    return util.Map(generated,func(b binding)vpr.Exp{
        if marked{
            first,known:=vpr.ScopedSourceLowerQuantifierCheckHead(b.result)
            if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
            if first!=nil{gobrautil.Violation(fmt.Sprintf("invalid trigger pattern (%s)",first.ReadableMessage()))}
            return b.result
        }
        requireValidTriggers(b.result.Check())
        return b.result
    })
}

// requireValidTriggers reports a violation if the check of a quantifier found an error.
func requireValidTriggers(errors []*vpr.ConsistencyError) {
	if len(errors) != 0 {
		gobrautil.Violation(fmt.Sprintf("invalid trigger pattern (%s)", errors[0].ReadableMessage()))
	}
}

// Assertion encodes assertions.
func (e *AssertionEncoding) Assertion(leafCtx combinators.Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	type expWriter = util.CodeWriter[vpr.Exp]

	ctx := assertionContext(leafCtx)
	return func(x in.Assertion) (expWriter, bool) {
		switch n := x.(type) {
		case *in.SepAnd:
            if e.sourceMode{
                // Source extractor captures both operands before
                // the first actual child Writer demand.
                left,right:=n.Left,n.Right
                return binaryExp(vpr.NewAnd,ctx.Assertion(left),func()expWriter{
                    return ctx.Assertion(right)
                },n),true
            }
			return binaryExp(vpr.NewAnd, ctx.Assertion(n.Left), func() expWriter {
				return ctx.Assertion(n.Right)
			}, n), true

		case *in.ExprAssertion:
			return ctx.Expression(n.Exp), true

		case *in.Let:
            if e.sourceMode{return scopedSourceLet(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.FlatMap(ctx.Assertion(n.In), func(exp vpr.Exp) expWriter {
				return util.Map(ctx.Expression(n.Right), func(r vpr.Exp) vpr.Exp {
					l := ctx.Variable(n.Left)
					return vpr.NewLet(l, r, exp, pos, info, errT)
				})
			}), true

		case *in.MagicWand:
            if e.sourceMode{
                // Source extractor captures both operands before
                // the first actual child Writer demand.
                left,right:=n.Left,n.Right
                return binaryExp(vpr.NewMagicWand,ctx.Assertion(left),func()expWriter{
                    return ctx.Assertion(right)
                },n),true
            }
			return binaryExp(vpr.NewMagicWand, ctx.Assertion(n.Left), func() expWriter {
				return ctx.Assertion(n.Right)
			}, n), true

		case *in.Implication:
            if e.sourceMode{
                // Source extractor captures both operands before
                // the first actual child Writer demand.
                left,right:=n.Left,n.Right
                return binaryExp(vpr.NewImplies,ctx.Expression(left),func()expWriter{
                    return ctx.Assertion(right)
                },n),true
            }
			return binaryExp(vpr.NewImplies, ctx.Expression(n.Left), func() expWriter {
				return ctx.Assertion(n.Right)
			}, n), true

		case *in.SepForall:
            if e.sourceMode{return scopedSourceSepForall(n,ctx),true}
			newVars := boundVarDecls(n.Vars, ctx)
			pos, info, errT := assertionMeta(n)
			return util.FlatMap(translateTriggers(n.Triggers, ctx), func(newTriggers []*vpr.Trigger) expWriter {
				return util.Map(util.CodePure(ctx.Assertion(n.Body)), func(newBody vpr.Exp) vpr.Exp {
					newForall := vpr.NewForall(newVars, newTriggers, newBody, pos, info, errT)
					desugaredForall := vpr.QuantifiedPermissions.DesugarSourceQuantifiedPermissionSyntax(newForall)
					triggeredForall := mapSeq(desugaredForall, autoTriggerDesugared)
					return rt.ReduceLeft(triggeredForall, func(a, b vpr.Exp) vpr.Exp { return vpr.NewAnd(a, b, pos, info, errT) })
				})
			}), true
		}
		return expWriter{}, false
	}
}

// Actual selected AssertionEncoding.scala66–71 PureLet type-pattern:
// read let.in for its first expression demand, then demand the variable
// in the val-binding map, then let.right. Metadata is first demanded
// by withSrc in the final yield, not before the child writers.
func scopedSourcePureLet(let *in.PureLet,ctx context.Context)util.CodeWriter[vpr.Exp]{
    type bodyBinding struct{exp vpr.Exp; l *vpr.LocalVarDecl}
    body:=util.Map(ctx.Expression(let.In),func(exp vpr.Exp)bodyBinding{
        return bodyBinding{exp,ctx.Variable(let.Left)}
    })
    return util.FlatMap(body,func(b bodyBinding)util.CodeWriter[vpr.Exp]{
        return util.Map(ctx.Expression(let.Right),func(r vpr.Exp)vpr.Exp{
            return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.Let{
                return vpr.NewLet(b.l,r,b.exp,pos,info,errT)
            },let)
        })
    })
}

// Actual selected AssertionEncoding.scala109–114 Let extractor:
// capture all three original operands before any assertion demand.
// The right expression precedes variable demand in its val-binding
// map; withSrc is a separate final yield map.
func scopedSourceLet(n *in.Let,ctx context.Context)util.CodeWriter[vpr.Exp]{
    left,right,op:=n.Left,n.Right,n.In
    type rightBinding struct{r vpr.Exp; l *vpr.LocalVarDecl}
    return util.FlatMap(ctx.Assertion(op),func(exp vpr.Exp)util.CodeWriter[vpr.Exp]{
        bound:=util.Map(ctx.Expression(right),func(r vpr.Exp)rightBinding{
            return rightBinding{r,ctx.Variable(left)}
        })
        return util.Map(bound,func(b rightBinding)vpr.Exp{
            return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.Let{
                return vpr.NewLet(b.l,b.r,exp,pos,info,errT)
            },n)
        })
    })
}

// Actual selected AssertionEncoding.scala114–123 outer quantified
// permission consumer. Underlying Silver desugaring and trigger
// generation are retained actual calls, not certified by this donor.
func scopedSourceSepForall(n *in.SepForall,ctx context.Context)util.CodeWriter[vpr.Exp]{
    vars,triggers,body:=n.Vars,n.Triggers,n.Body
    if n.ScopedSourceQuantifierMarked(){
        fields,known:=n.ScopedSourceQuantifierFields()
        if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
        return scopedSourceSepForallRetained(n,fields,body,ctx)
    }
    newVars:=boundVarDecls(vars,ctx)
    sourceVars:=vpr.ScopedSourceMappedQuantifierDecls(newVars)
    pos,info,errT:=assertionMeta(n)
    type binding struct{body vpr.Exp; forall *vpr.Forall; desugared,triggered []vpr.Exp; reduced vpr.Exp}
    return util.FlatMap(translateTriggers(triggers,ctx),func(newTriggers []*vpr.Trigger)util.CodeWriter[vpr.Exp]{
        sourceTriggers:=vpr.ScopedSourceSequencedQuantifierTriggers(newTriggers)
        generated:=util.Map(util.CodePure(ctx.Assertion(body)),func(newBody vpr.Exp)binding{
            newForall:=vpr.ScopedSourceNewQuantifierForall(newVars,newTriggers,newBody,pos,info,errT,sourceVars,sourceTriggers)
            desugared:=vpr.QuantifiedPermissions.DesugarSourceQuantifiedPermissionSyntax(newForall)
            triggered:=mapSeq(desugared,autoTriggerDesugared)
            // Pinned QuantifiedPermissions.scala165–291 returns Seq(source)
            // leaves (immutable List) with recursive map/concat. Scala
            // IterableOnceOps.reduce delegates to reduceLeft on this
            // sequential collection. Preserve the actual exception class
            // for empty, rather than rt.ReduceLeft's IllegalArgumentException.
            if len(triggered)==0{panic(rt.NewThrowableOf("java.lang.UnsupportedOperationException","empty.reduceLeft"))}
            reduced:=triggered[0]
            for _,next:=range triggered[1:]{reduced=vpr.NewAnd(reduced,next,pos,info,errT)}
            return binding{newBody,newForall,desugared,triggered,reduced}
        })
        return util.Map(generated,func(b binding)vpr.Exp{return b.reduced})
    })
}

// autoTriggerDesugared adds triggers to the quantifiers produced by desugaring the quantified permission syntax.
// Desugaring a quantified inhale-exhale assertion desugars the inhaling and the exhaling view
// separately and wraps the resulting quantifiers in inhale-exhale assertions, which is why we
// have to look through these wrappers.
func autoTriggerDesugared(desugared vpr.Exp) vpr.Exp {
	switch n := desugared.(type) {
	case *vpr.Forall:
		return n.AutoTrigger()
	case *vpr.InhaleExhaleExp:
		return vpr.NewInhaleExhaleExp(autoTriggerDesugared(n.In()), autoTriggerDesugared(n.Ex()), n.Pos(), n.Info(), n.ErrT())
	default:
		return desugared
	}
}

// assertionStmt is Scala `for { v <- ctx.assertion(ass) } yield withSrc(build(v), n)`.
func assertionStmt[T vpr.Stmt](
	build func(vpr.Exp, vpr.Position, vpr.Info, vpr.ErrorTrafo) T,
	ass in.Assertion,
	n in.Node,
	ctx context.Context,
) util.CodeWriter[vpr.Stmt] {
	return util.Map(ctx.Assertion(ass), func(v vpr.Exp) vpr.Stmt {
		pos, info, errT := assertionMeta(n)
		return build(v, pos, info, errT)
	})
}

// Statement encodes assertion statements and the package and apply statements of magic wands.
func (e *AssertionEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	type stmtWriter = util.CodeWriter[vpr.Stmt]

	ctx := assertionContext(leafCtx)
	return func(x in.Stmt) (stmtWriter, bool) {
		switch n := x.(type) {
		case *in.Assert:
			return assertionStmt(vpr.NewAssert, n.Ass, n, ctx), true

		case *in.Refute:
			return assertionStmt(vpr.NewRefute, n.Ass, n, ctx), true

		case *in.Assume:
			// Assumes are later rewritten
			return assertionStmt(vpr.NewAssume, n.Ass, n, ctx), true

		case *in.Inhale:
			return assertionStmt(vpr.NewInhale, n.Ass, n, ctx), true

		case *in.Exhale:
			return assertionStmt(vpr.NewExhale, n.Ass, n, ctx), true

		case *in.AssignSuchThat:
            if e.sourceMode{return scopedSourceAssignSuchThat(n,ctx),true}
			return assignSuchThat(n, ctx), true

		case *in.AssertByProof:
            if e.sourceMode{return scopedSourceAssertByProof(n,ctx),true}
			return assertByProof(n, ctx), true

		case *in.AssertByContra:
            if e.sourceMode{return scopedSourceAssertByContra(n,ctx),true}
			return assertByContra(n, ctx), true

		case *in.PackageWand:
            if e.sourceMode{return scopedSourcePackageWand(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.FlatMap(ctx.Assertion(n.Wand), func(v vpr.Exp) stmtWriter {
				w := rt.As[*vpr.MagicWand](v)
				var block []stmtWriter
				if n.Block.Defined {
					block = append(block, ctx.Statement(n.Block.Value))
				}
				return util.Map(util.SequenceWriters(block), func(s []vpr.Stmt) vpr.Stmt {
					return vpr.NewPackage(w, util.Seqn(s, pos, info, errT), pos, info, errT)
				})
			}), true

		case *in.ApplyWand:
            if e.sourceMode{return scopedSourceApplyWand(n,ctx),true}
			pos, info, errT := assertionMeta(n)
			return util.Map(ctx.Assertion(n.Wand), func(v vpr.Exp) vpr.Stmt {
				return vpr.NewApply(rt.As[*vpr.MagicWand](v), pos, info, errT)
			}), true
		}
		return stmtWriter{}, false
	}
}

// Actual selected AssertionEncoding.scala217–225. The source
// val-binding map (v,w) precedes optional block conversion/translation.
// Retain both values as a local projection; no exposed Tuple identity.
type sourceWandBinding struct{v vpr.Exp; w *vpr.MagicWand}

func scopedSourcePackageWand(n *in.PackageWand,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    wandArg,blockOpt:=n.Wand,n.Block // source extractor operands before metadata
    pos,info,errT:=assertionMeta(n)
    wand:=util.Map(ctx.Assertion(wandArg),func(v vpr.Exp)sourceWandBinding{
        return sourceWandBinding{v,rt.As[*vpr.MagicWand](v)}
    })
    return util.FlatMap(wand,func(b sourceWandBinding)util.CodeWriter[vpr.Stmt]{
        // blockOpt.toVector.map(ctx.statement): empty does not demand
        // statement; Some invokes exactly once after the cast.
        var blockWriters []util.CodeWriter[vpr.Stmt]
        if blockOpt.Defined{blockWriters=[]util.CodeWriter[vpr.Stmt]{ctx.Statement(blockOpt.Value)}}
        return util.Map(util.SequenceWriters(blockWriters),func(stmts []vpr.Stmt)vpr.Stmt{
            script:=util.Seqn(stmts,pos,info,errT)
            return vpr.NewPackage(b.w,script,pos,info,errT)
        })
    })
}

// Actual selected AssertionEncoding.scala226–229: separate source
// val-binding map, followed by the final yield map constructing Apply.
func scopedSourceApplyWand(n *in.ApplyWand,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    wandArg:=n.Wand // source extractor operand before metadata
    pos,info,errT:=assertionMeta(n)
    wand:=util.Map(ctx.Assertion(wandArg),func(v vpr.Exp)sourceWandBinding{
        return sourceWandBinding{v,rt.As[*vpr.MagicWand](v)}
    })
    return util.Map(wand,func(b sourceWandBinding)vpr.Stmt{
        return vpr.NewApply(b.w,pos,info,errT)
    })
}

// assignSuchThat encodes `var x T :| P` as
//
//	assert exists x' : T :: P[x -> x']
//	inhale P
//
// The local variable `x` is already registered as a block-level Viper decl by the
// desugarer (via `declare`), so it is in scope after the statement.
// The existential carries `cond`'s source info so error messages show
// just `P` rather than the whole `var x T :| P` statement.
func assignSuchThat(n *in.AssignSuchThat, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	type unitWriter = util.CodeWriter[util.Unit]

	pos, info, errT := assertionMeta(n)
	condPos, condInfo, condErrT := assertionMeta(n.Cond)
	boundVar := in.NewBoundVar(n.V.Id+"_B", n.V.Typ.WithAddressability(theory.BoundVariable), n.V.Info)
	renamedCond := renameVar(n.Cond, n.V, boundVar).(in.Expr)
	condAss := in.NewExprAssertion(n.Cond, n.Info)
	vprBoundVar := ctx.Variable(boundVar)

	w := util.FlatMap(ctx.Expression(renamedCond), func(vprBody vpr.Exp) unitWriter {
		existsExpr := vpr.NewExists([]*vpr.LocalVarDecl{vprBoundVar}, nil, vprBody, condPos, condInfo, condErrT).AutoTrigger()
		return util.FlatMap(ctx.Assertion(condAss), func(condEnc vpr.Exp) unitWriter {
			return util.FlatMap(util.CodeAssertStmtInContext(ctx,existsExpr, func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
				return reporting.NewAssignSuchThatError(info).DueTo(reporting.NewAssignSuchThatNoWitnessError(info))
			}), func(util.Unit) unitWriter {
				return util.CodeWrite(vpr.NewInhale(condEnc, pos, info, errT))
			})
		})
	})
	return util.Map(util.CodeSeqnUnits([]unitWriter{w}), func(s *vpr.Seqn) vpr.Stmt { return s })
}

// Actual selected AssertionEncoding.scala140–165. The singleton
// Map[LocalVar,Node] replacement is admitted only by its closed typed
// source strategy; no ordinary reflection rename on unknown input.
func scopedSourceAssignSuchThat(n *in.AssignSuchThat,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    type unitWriter=util.CodeWriter[util.Unit]
    type existsBinding struct{body vpr.Exp; exists *vpr.Exists}
    condPos,condInfo,condErrT:=assertionMeta(n.Cond)
    if !in.ScopedSourceAssignSuchThatTarget(n.V){panic(in.ScopedLookupTableUnavailable{Stage:"source AssignSuchThat LocalVar target"})}
    boundVar:=in.NewBoundVar(n.V.Id+"_B",n.V.Typ.WithAddressability(theory.BoundVariable),n.V.Info)
    renamedCond,known:=in.ScopedSourceAssignSuchThatReplace(n.Cond,n.V,boundVar)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"source AssignSuchThat LocalVar replacement"})}
    condAss:=in.NewExprAssertion(n.Cond,n.Info)
    vprBoundVar:=ctx.Variable(boundVar)
    bound:=util.Map(ctx.Expression(renamedCond),func(vprBody vpr.Exp)existsBinding{
        exists:=vpr.NewExists([]*vpr.LocalVarDecl{vprBoundVar},nil,vprBody,condPos,condInfo,condErrT).AutoTrigger()
        return existsBinding{vprBody,exists}
    })
    w:=util.FlatMap(bound,func(b existsBinding)unitWriter{
        return util.FlatMap(ctx.Assertion(condAss),func(condEnc vpr.Exp)unitWriter{
            asserted:=util.CodeAssertStmtInContext(ctx,b.exists,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
                return reporting.NewAssignSuchThatError(info).DueTo(reporting.NewAssignSuchThatNoWitnessError(info))
            })
            return util.FlatMap(asserted,func(util.Unit)unitWriter{
                inhale:=combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.Inhale{
                    return vpr.NewInhale(condEnc,pos,info,errT)
                },n)
                return util.Map(util.CodeWrite(inhale),func(util.Unit)util.Unit{return util.Unit{}})
            })
        })
    })
    return util.Map(util.CodeSeqnUnits([]unitWriter{w}),func(s *vpr.Seqn)vpr.Stmt{return s})
}

// renameVar is Scala `n.replace(Map(from -> to))`. It visits n top-down over the constructor arguments and
// replaces every local variable that is equal to `from`, i.e. that has the same id and type; the info is
// not compared. `to` is inserted as is, and all rebuilt nodes keep their info.
func renameVar(n in.Node, from *in.LocalVar, to in.Node) in.Node {
	if v, ok := n.(*in.LocalVar); ok && v.Id == from.Id && in.EqualTypes(v.Typ, from.Typ) {
		return to
	}
	children := in.Children(n)
	changed := false
	for i, child := range children {
		if renamed, ok := renameVarInChild(child, from, to); ok {
			children[i], changed = renamed, true
		}
	}
	if !changed {
		return n
	}
	return in.WithChildren(n, children, true)
}

// renameVarInChild applies renameVar to the nodes in a constructor argument, which is a node, a
// collection, an option or tuple (both are structs), or a value without nodes. It returns a changed
// copy and true, or the argument itself and false if there is nothing to replace.
func renameVarInChild(child reflect.Value, from *in.LocalVar, to in.Node) (reflect.Value, bool) {
	switch child.Kind() {
	case reflect.Invalid:
		return child, false
	case reflect.Pointer, reflect.Interface, reflect.Slice, reflect.Map:
		if child.IsNil() {
			return child, false
		}
	}
	if m,ok:=child.Interface().(in.SourceIndexedExprMap);ok{
        changed:=false
        next,known:=m.MapValues(func(_ *big.Int,value in.Expr)(in.Expr,bool){
            renamed:=renameVar(value,from,to)
            if renamed==value{return value,true}
            changed=true
            expr,ok:=renamed.(in.Expr)
            if !ok{return nil,false}
            return expr,true
        })
        if !known{panic("source indexed expression Map rename unavailable")}
        if !changed{return child,false}
        return reflect.ValueOf(next),true
    }
    if m,ok:=child.Interface().(in.SourceClosureParamMap);ok{
        changed:=false
        next,known:=m.MapValues(func(_ int32,value in.Expr)(in.Expr,bool){
            renamed:=renameVar(value,from,to)
            if renamed==value{return value,true}
            changed=true
            expr,ok:=renamed.(in.Expr)
            if !ok{return nil,false}
            return expr,true
        })
        if !known{panic("source ClosureSpec parameter Map rename unavailable")}
        if !changed{return child,false}
        return reflect.ValueOf(next),true
    }
	if n, ok := child.Interface().(in.Node); ok {
		renamed := renameVar(n, from, to)
		return reflect.ValueOf(renamed), renamed != n
	}

	result, changed := child, false
	switch child.Kind() {
	case reflect.Slice:
		for i := 0; i < child.Len(); i++ {
			if renamed, ok := renameVarInChild(child.Index(i), from, to); ok {
				if !changed {
					result, changed = reflect.MakeSlice(child.Type(), child.Len(), child.Len()), true
					reflect.Copy(result, child)
				}
				result.Index(i).Set(renamed)
			}
		}
	case reflect.Map:
		// the keys of maps are integers
		for _, key := range child.MapKeys() {
			if renamed, ok := renameVarInChild(child.MapIndex(key), from, to); ok {
				if !changed {
					result, changed = reflect.MakeMapWithSize(child.Type(), child.Len()), true
					for _, k := range child.MapKeys() {
						result.SetMapIndex(k, child.MapIndex(k))
					}
				}
				result.SetMapIndex(key, renamed)
			}
		}
	case reflect.Struct:
		for i := 0; i < child.NumField(); i++ {
			if !child.Type().Field(i).IsExported() {
				continue
			}
			if renamed, ok := renameVarInChild(child.Field(i), from, to); ok {
				if !changed {
					result, changed = reflect.New(child.Type()).Elem(), true
					result.Set(child)
				}
				result.Field(i).Set(renamed)
			}
		}
	}
	return result, changed
}

// assertByProof encodes, in Dafny-style,
//
//	assert P by { L }
//	   ~~>
//	if(*) { L; assert P; assume false }; assume P
func assertByProof(n *in.AssertByProof, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	type unitWriter = util.CodeWriter[util.Unit]
	type stmtWriter = util.CodeWriter[vpr.Stmt]

	pos, info, errT := assertionMeta(n)
	name, ok := ctx.FreshNames().Next()
	if !ok {
		gobrautil.Violation("fresh name iterator exhausted")
	}
	nonDetChoice := in.NewLocalVar(name, in.NewBoolT(theory.ExclusiveVariable), n.Info)
	nonDetDecl := vpr.NewLocalVarDecl(nonDetChoice.Id, ctx.Typ(nonDetChoice.Typ), pos, info, errT)
	return util.FlatMap(util.CodeLocal(nonDetDecl), func(util.Unit) stmtWriter {
		return util.FlatMap(ctx.Assertion(in.NewExprAssertion(nonDetChoice, n.Info)), func(cond vpr.Exp) stmtWriter {
			return util.FlatMap(ctx.Assertion(n.Ass), func(p vpr.Exp) stmtWriter {
				// L
				branch := util.FlatMap(ctx.Statement(n.Proof), func(proof vpr.Stmt) unitWriter {
					return util.FlatMap(util.CodeWrite(proof), func(util.Unit) unitWriter {
						// assert P
						return util.FlatMap(util.CodeAssertStmtInContext(ctx,p, func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
							return reporting.NewAssertByError(info).DueTo(reporting.NewAssertByProofBodyError(info))
						}), func(util.Unit) unitWriter {
							// assume false
							return util.CodeAssume(vpr.NewFalseLit(pos, info, errT))
						})
					})
				})
				return util.Map(util.CodeSeqnUnits([]unitWriter{branch}), func(thenBranch *vpr.Seqn) vpr.Stmt {
					ifStmt := vpr.NewIf(cond, thenBranch, util.Nop(pos, info, errT), pos, info, errT)
					assumeP := vpr.NewAssume(p, pos, info, errT)
					return util.Seqn([]vpr.Stmt{ifStmt, assumeP}, pos, info, errT)
				})
			})
		})
	})
}

// assertByContra encodes
//
//	assert P by contra { L }
//	   ~~>
//	if (!P) { L; assert false }
func assertByContra(n *in.AssertByContra, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	type unitWriter = util.CodeWriter[util.Unit]

	pos, info, errT := assertionMeta(n)
	return util.FlatMap(ctx.Assertion(n.Ass), func(p vpr.Exp) util.CodeWriter[vpr.Stmt] {
		cond := vpr.NewNot(p, pos, info, errT)
		// L
		branch := util.FlatMap(ctx.Statement(n.Proof), func(proof vpr.Stmt) unitWriter {
			return util.FlatMap(util.CodeWrite(proof), func(util.Unit) unitWriter {
				// assert false
				return util.CodeAssertStmtInContext(ctx,vpr.NewFalseLit(pos, info, errT), func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
					return reporting.NewAssertByError(info).DueTo(reporting.NewAssertByContraBodyError(info))
				})
			})
		})
		return util.Map(util.CodeSeqnUnits([]unitWriter{branch}), func(thenBranch *vpr.Seqn) vpr.Stmt {
			return vpr.NewIf(cond, thenBranch, util.Nop(pos, info, errT), pos, info, errT)
		})
	})
}

// scopedSourceAssertByProof retains every source Writer generator and
// each independent withSrc call at its actual demand point.
// AssertionEncoding.scala167–193; no shared eager metadata tuple.
func scopedSourceAssertByProof(n *in.AssertByProof,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    type unitWriter=util.CodeWriter[util.Unit]
    type stmtWriter=util.CodeWriter[vpr.Stmt]
    type branchBinding struct{branch *vpr.Seqn; ifStmt *vpr.If; assumeP *vpr.Assume}
    name,ok:=ctx.FreshNames().Next()
    if !ok{gobrautil.Violation("fresh name iterator exhausted")}
    nonDetChoice:=in.NewLocalVar(name,in.NewBoolT(theory.ExclusiveVariable),n.Info)
    // The first curried constructor list is evaluated before withSrc.
    id:=nonDetChoice.Id
    typ:=ctx.Typ(nonDetChoice.Typ)
    decl:=combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.LocalVarDecl{
        return vpr.NewLocalVarDecl(id,typ,pos,info,errT)
    },n)
    return util.FlatMap(util.CodeLocal(decl),func(util.Unit)stmtWriter{
        return util.FlatMap(ctx.Assertion(in.NewExprAssertion(nonDetChoice,n.Info)),func(cond vpr.Exp)stmtWriter{
            return util.FlatMap(ctx.Assertion(n.Ass),func(p vpr.Exp)stmtWriter{
                branch:=util.FlatMap(ctx.Statement(n.Proof),func(proof vpr.Stmt)unitWriter{
                    return util.FlatMap(util.CodeWrite(proof),func(util.Unit)unitWriter{
                        asserted:=util.CodeAssertStmtInContext(ctx,p,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
                            return reporting.NewAssertByError(info).DueTo(reporting.NewAssertByProofBodyError(info))
                        })
                        return util.FlatMap(asserted,func(util.Unit)unitWriter{
                            falseLit:=combinators.WithSrc(vpr.NewFalseLit,n)
                            return util.Map(util.CodeAssume(falseLit),func(ass util.Unit)util.Unit{return ass})
                        })
                    })
                })
                binding:=util.Map(util.CodeSeqnUnits([]unitWriter{branch}),func(thenBranch *vpr.Seqn)branchBinding{
                    nop:=combinators.WithSrc(util.Nop,n)
                    ifStmt:=combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.If{
                        return vpr.NewIf(cond,thenBranch,nop,pos,info,errT)
                    },n)
                    assumeP:=combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.Assume{
                        return vpr.NewAssume(p,pos,info,errT)
                    },n)
                    return branchBinding{thenBranch,ifStmt,assumeP}
                })
                return util.Map(binding,func(b branchBinding)vpr.Stmt{
                    stmts:=[]vpr.Stmt{b.ifStmt,b.assumeP}
                    return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.Seqn{
                        return util.Seqn(stmts,pos,info,errT)
                    },n)
                })
            })
        })
    })
}

// scopedSourceAssertByContra follows AssertionEncoding.scala195–215,
// including map(cond), final inner map(ass), then one fresh outer withSrc.
func scopedSourceAssertByContra(n *in.AssertByContra,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    type unitWriter=util.CodeWriter[util.Unit]
    type conditionBinding struct{p vpr.Exp; cond *vpr.Not}
    condition:=util.Map(ctx.Assertion(n.Ass),func(p vpr.Exp)conditionBinding{
        cond:=combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.Not{
            return vpr.NewNot(p,pos,info,errT)
        },n)
        return conditionBinding{p,cond}
    })
    return util.FlatMap(condition,func(c conditionBinding)util.CodeWriter[vpr.Stmt]{
        branch:=util.FlatMap(ctx.Statement(n.Proof),func(proof vpr.Stmt)unitWriter{
            return util.FlatMap(util.CodeWrite(proof),func(util.Unit)unitWriter{
                falseLit:=combinators.WithSrc(vpr.NewFalseLit,n)
                asserted:=util.CodeAssertStmtInContext(ctx,falseLit,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
                    return reporting.NewAssertByError(info).DueTo(reporting.NewAssertByContraBodyError(info))
                })
                return util.Map(asserted,func(ass util.Unit)util.Unit{return ass})
            })
        })
        return util.Map(util.CodeSeqnUnits([]unitWriter{branch}),func(thenBranch *vpr.Seqn)vpr.Stmt{
            nop:=combinators.WithSrc(util.Nop,n)
            return combinators.WithSrc(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.If{
                return vpr.NewIf(c.cond,thenBranch,nop,pos,info,errT)
            },n)
        })
    })
}

// boundVarDecls is Scala `vars map ctx.variable`.
func boundVarDecls(vars []*in.BoundVar, ctx context.Context) []*vpr.LocalVarDecl {
	return mapSeq(vars, func(v *in.BoundVar) *vpr.LocalVarDecl { return ctx.Variable(v) })
}

// translateTrigger is Scala `trigger(trigger)(ctx)`.
func translateTrigger(trigger *in.Trigger, ctx context.Context) util.CodeWriter[*vpr.Trigger] {
	pos, info, errT := assertionMeta(trigger)
    if trigger.ScopedSourceTriggerExprsMarked(){
        terms,known:=trigger.ScopedSourceTriggerExprs()
        if !known{panic(scopedSourceExplicitTriggerUnavailable{})}
        writers:=make([]util.CodeWriter[vpr.Exp],terms.Len())
        for i:=range writers{writers[i]=ctx.TriggerExpr(terms.At(i))}
        sequence:=util.ScopedSourceSequenceWriters(in.NewSourceDesugarResultVectorFromMappedResult(writers))
        return util.Map(sequence,func(es in.SourceDesugarResultVector[vpr.Exp])*vpr.Trigger{
            t,known:=vpr.ScopedSourceNewExplicitTrigger(es.SourceEffects(),pos,info,errT)
            if !known{panic(scopedSourceExplicitTriggerUnavailable{})}
            return t
        })
    }
	return util.Map(util.SequenceWriters(mapSeq(trigger.Exprs, ctx.TriggerExpr)), func(expr []vpr.Exp) *vpr.Trigger {
		return vpr.NewTrigger(expr, pos, info, errT)
	})
}

// translateTriggers is Scala `sequence(triggers map (trigger(_)(ctx)))`.
func translateTriggers(triggers []*in.Trigger, ctx context.Context) util.CodeWriter[[]*vpr.Trigger] {
	return util.SequenceWriters(mapSeq(triggers, func(t *in.Trigger) util.CodeWriter[*vpr.Trigger] { return translateTrigger(t, ctx) }))
}

// quantifierResult is the Scala tuple (Seq[vpr.LocalVarDecl], Seq[vpr.Trigger], vpr.Exp).
type quantifierResult struct {
	vars     []*vpr.LocalVarDecl
	triggers []*vpr.Trigger
	body     vpr.Exp
}

// quantifier translates the variables, the triggers and the body of a quantifier, in this order.
func quantifier(vars []*in.BoundVar, triggers []*in.Trigger, body in.Expr, ctx context.Context) util.CodeWriter[quantifierResult] {
	newVars := boundVarDecls(vars, ctx)
	return util.FlatMap(translateTriggers(triggers, ctx), func(newTriggers []*vpr.Trigger) util.CodeWriter[quantifierResult] {
		return util.Map(ctx.Expression(body), func(newBody vpr.Exp) quantifierResult {
			return quantifierResult{vars: newVars, triggers: newTriggers, body: newBody}
		})
	})
}


// Actual source quantifier Vector producer (AssertionEncoding.scala238–244).
// Capture the mapped variable result at its real source yield, then the
// sequenced trigger Vector at its result, before the original body writer.
// Unsupported native projections remain ordinary/unbound; no trigger
// generator or AutoTrigger behavior is changed here.
type scopedSourceQuantifierResult struct{
    vars []*vpr.LocalVarDecl
    triggers []*vpr.Trigger
    body vpr.Exp
    sourceVars vpr.ScopedSourceQuantifierDeclVector
    sourceTriggers vpr.ScopedSourceQuantifierTriggerVector
}
func scopedSourceQuantifier(vars []*in.BoundVar,triggers []*in.Trigger,body in.Expr,ctx context.Context)util.CodeWriter[scopedSourceQuantifierResult]{
    newVars:=boundVarDecls(vars,ctx)
    sourceVars:=vpr.ScopedSourceMappedQuantifierDecls(newVars)
    return util.FlatMap(translateTriggers(triggers,ctx),func(newTriggers []*vpr.Trigger)util.CodeWriter[scopedSourceQuantifierResult]{
        sourceTriggers:=vpr.ScopedSourceSequencedQuantifierTriggers(newTriggers)
        return util.Map(ctx.Expression(body),func(newBody vpr.Exp)scopedSourceQuantifierResult{
            return scopedSourceQuantifierResult{newVars,newTriggers,newBody,sourceVars,sourceTriggers}
        })
    })
}

type scopedSourceExplicitTriggerUnavailable struct{}
func(scopedSourceExplicitTriggerUnavailable)Error()string{return "actual source explicit Trigger Vector unavailable"}

type scopedSourceQuantifierVectorUnavailable struct{}
func(scopedSourceQuantifierVectorUnavailable)Error()string{return "actual source quantifier variable or trigger Vector unavailable"}

// Actual vars.map(ctx.variable) on the retained original internal
// source Vector; only the actual mapped lower result cell is carried.
func scopedSourceQuantifierVars(vars in.SourceDesugarResultVector[*in.BoundVar],ctx context.Context)in.SourceDesugarResultVector[*vpr.LocalVarDecl]{
    values:=make([]*vpr.LocalVarDecl,vars.Len())
    for i:=range values{values[i]=ctx.Variable(vars.At(i))}
    return in.NewSourceDesugarResultVectorFromMappedResult(values)
}
func scopedSourceQuantifierTriggers(triggers in.SourceDesugarResultVector[*in.Trigger],ctx context.Context)util.CodeWriter[in.SourceDesugarResultVector[*vpr.Trigger]]{
    ws:=make([]util.CodeWriter[*vpr.Trigger],triggers.Len())
    for i:=range ws{ws[i]=translateTrigger(triggers.At(i),ctx)}
    return util.ScopedSourceSequenceWriters(in.NewSourceDesugarResultVectorFromMappedResult(ws))
}
func scopedSourceQuantifierRetained(fields in.SourceInternalQuantifierFields,body in.Expr,ctx context.Context)util.CodeWriter[scopedSourceQuantifierResult]{
    vars:=scopedSourceQuantifierVars(fields.Vars,ctx)
    sourceVars,known:=vpr.ScopedSourceQuantifierDeclFromLower(vars.SourceEffects())
    if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
    return util.FlatMap(scopedSourceQuantifierTriggers(fields.Triggers,ctx),func(triggers in.SourceDesugarResultVector[*vpr.Trigger])util.CodeWriter[scopedSourceQuantifierResult]{
        sourceTriggers,known:=vpr.ScopedSourceQuantifierTriggerFromLower(triggers.SourceEffects())
        if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
        return util.Map(ctx.Expression(body),func(newBody vpr.Exp)scopedSourceQuantifierResult{
            return scopedSourceQuantifierResult{vars.Values(),triggers.Values(),newBody,sourceVars,sourceTriggers}
        })
    })
}
// Actual SepForall source order differs: vars.map BEFORE original
// metadata. Source trigger Writer then pure assertion body, actual
// constructor and actual selected source permission syntax
// transformation retain source collection owners through final yield.
func scopedSourceSepForallRetained(n *in.SepForall,fields in.SourceInternalQuantifierFields,body in.Assertion,ctx context.Context)util.CodeWriter[vpr.Exp]{
    vars:=scopedSourceQuantifierVars(fields.Vars,ctx)
    sourceVars,known:=vpr.ScopedSourceQuantifierDeclFromLower(vars.SourceEffects())
    if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
    pos,info,errT:=assertionMeta(n)
    type binding struct{body vpr.Exp;forall *vpr.Forall;result vpr.ScopedSourceQuantifiedPermissionSyntaxResult}
    return util.FlatMap(scopedSourceQuantifierTriggers(fields.Triggers,ctx),func(triggers in.SourceDesugarResultVector[*vpr.Trigger])util.CodeWriter[vpr.Exp]{
        sourceTriggers,known:=vpr.ScopedSourceQuantifierTriggerFromLower(triggers.SourceEffects())
        if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
        generated:=util.Map(util.CodePure(ctx.Assertion(body)),func(newBody vpr.Exp)binding{
            forall:=vpr.ScopedSourceNewQuantifierForall(vars.Values(),triggers.Values(),newBody,pos,info,errT,sourceVars,sourceTriggers)
            if _,_,known:=vpr.ScopedSourceReadQuantifierVectors(forall);!known{panic(scopedSourceQuantifierVectorUnavailable{})}
            result,known:=vpr.ScopedSourceQuantifiedPermissionSyntax(forall,scopedSourceAutoTriggerDesugared,func(a,b vpr.Exp)(vpr.Exp,bool){
                return vpr.NewAnd(a,b,pos,info,errT),true
            })
            if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
            return binding{newBody,forall,result}
        })
        return util.Map(generated,func(b binding)vpr.Exp{
            reduced,known:=b.result.Reduced()
            if !known{panic(scopedSourceQuantifierVectorUnavailable{})}
            return reduced
        })
    })
}
// Actual selected recursion of AssertionEncoding.autoTriggerDesugared:
// Forall gets original same-cell lower source autoTrigger, wrapper
// recurses in then ex before independent metadata/constructor.
func scopedSourceAutoTriggerDesugared(desugared vpr.Exp)(vpr.Exp,bool){
    switch x:=desugared.(type){
    case *vpr.Forall:
        result,known:=vpr.ScopedSourceLowerQuantifierAutoTrigger(x)
        if !known{return nil,false}
        return result,true
    case *vpr.InhaleExhaleExp:
        inhaling,known:=scopedSourceAutoTriggerDesugared(x.In())
        if !known{return nil,false}
        exhaling,known:=scopedSourceAutoTriggerDesugared(x.Ex())
        if !known{return nil,false}
        return vpr.NewInhaleExhaleExp(inhaling,exhaling,x.Pos(),x.Info(),x.ErrT()),true
    default:
        return desugared,true
    }
}
