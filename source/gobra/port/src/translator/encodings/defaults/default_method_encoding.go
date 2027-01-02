// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/defaults/DefaultMethodEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Writers are strict in Scala, too, so the translation computes them in source order and then combines
// their sums in that order. This file also holds the helpers shared by the default encodings.

package defaults

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// DefaultMethodEncoding mirrors class DefaultMethodEncoding extends Encoding.
type DefaultMethodEncoding struct {
	combinators.Encoding
}

var _ combinators.Encoding = (*DefaultMethodEncoding)(nil)

func NewDefaultMethodEncoding() *DefaultMethodEncoding {
	e := &DefaultMethodEncoding{}
	e.Encoding = newEncodingBase(e)
	return e
}

func (e *DefaultMethodEncoding) Method(ctx combinators.Context) rt.PF[in.Member, util.MemberWriter[*vpr.Method]] {
	return func(m in.Member) (util.MemberWriter[*vpr.Method], bool) {
		switch x := m.(type) {
		case *in.Method:
			return e.MethodDefault(x, ctx), true
		case *in.Function:
			return e.FunctionDefault(x, ctx), true
		}
		return util.MemberWriter[*vpr.Method]{}, false
	}
}

func (*DefaultMethodEncoding) MethodDefault(x *in.Method, encCtx combinators.Context) util.MemberWriter[*vpr.Method] {
    if x.ScopedSourceImpureMarked(){
        fields,known:=x.ScopedSourceImpureFields();if !known{panic(sourceImpureEncodingUnavailable{})}
        return sourceEncodeImpureMethod(x,func()string{return x.Name.UniqueName},func()*in.ParameterIn{return x.Receiver},fields,encCtx)
    }
	pos, info, errT := metaOf(x)
	ctx := fullContext(encCtx)

	vRecv := ctx.Variable(x.Receiver)
	vRecvPres := varPreconditions([]*in.ParameterIn{x.Receiver}, ctx)

	vArgs := variables(x.Args, ctx)
	vArgPres := varPreconditions(x.Args, ctx)

	vResults := variables(x.Results, ctx)
	vResultPosts := varPostconditions(x.Results, ctx)
	vResultInit := util.CodeSeqns(mapSlice(x.Results, func(r *in.ParameterOut) util.CodeWriter[vpr.Stmt] {
		return ctx.Initialization(r)
	}))

	return util.FlatMap(util.SequenceWriters(append(append(append([]util.MemberWriter[vpr.Exp]{}, vRecvPres...), vArgPres...), mapSlice(x.Pres, ctx.Precondition)...)), func(pres []vpr.Exp) util.MemberWriter[*vpr.Method] {
		return util.FlatMap(util.SequenceWriters(append(append([]util.MemberWriter[vpr.Exp]{}, vResultPosts...), mapSlice(x.Posts, ctx.Postcondition)...)), func(posts []vpr.Exp) util.MemberWriter[*vpr.Method] {
			return util.FlatMap(measures(x.TerminationMeasures, ctx), func(measures []vpr.Exp) util.MemberWriter[*vpr.Method] {
				var vBody util.MemberWriter[rt.Option[*vpr.Seqn]]
				if b := x.Body; b != nil {
					block := util.MemberBlock(util.FlatMap(vResultInit, func(init *vpr.Seqn) util.CodeWriter[vpr.Stmt] {
						return util.Map(ctx.Statement(b), func(core vpr.Stmt) vpr.Stmt {
							return util.Seqn([]vpr.Stmt{init, core}, pos, info, errT)
						})
					}))
					vBody = util.Map(block, rt.Some[*vpr.Seqn])
				} else {
					vBody = util.UnitWriter[util.MemberKind](rt.None[*vpr.Seqn]())
				}
				return util.Map(vBody, func(body rt.Option[*vpr.Seqn]) *vpr.Method {
					annotatedInfo := attachAnnotations(x.BackendAnnotations, info)
					return vpr.NewMethod(x.Name.UniqueName, append([]*vpr.LocalVarDecl{vRecv}, vArgs...), vResults, append(append([]vpr.Exp{}, pres...), measures...), posts, body, pos, annotatedInfo, errT)
				})
			})
		})
	})
}

func (*DefaultMethodEncoding) FunctionDefault(x *in.Function, encCtx combinators.Context) util.MemberWriter[*vpr.Method] {
    if x.ScopedSourceImpureMarked(){
        fields,known:=x.ScopedSourceImpureFields();if !known{panic(sourceImpureEncodingUnavailable{})}
        _,hasOrigin:=x.Info.Origin()
        rt.Assert(hasOrigin,func()string{return x.String()+" has no defined source"})
        return sourceEncodeImpureMethod(x,func()string{return x.Name.Name},nil,fields,encCtx)
    }
	_, hasOrigin := x.Info.Origin()
	rt.Assert(hasOrigin, func() string { return x.String() + " has no defined source" })

	pos, info, errT := metaOf(x)
	ctx := fullContext(encCtx)

	vArgs := variables(x.Args, ctx)
	vArgPres := varPreconditions(x.Args, ctx)

	vResults := variables(x.Results, ctx)
	vResultPosts := varPostconditions(x.Results, ctx)
	vResultInit := util.CodeSeqns(mapSlice(x.Results, func(r *in.ParameterOut) util.CodeWriter[vpr.Stmt] {
		return ctx.Initialization(r)
	}))

	return util.FlatMap(util.SequenceWriters(append(append([]util.MemberWriter[vpr.Exp]{}, vArgPres...), mapSlice(x.Pres, ctx.Precondition)...)), func(pres []vpr.Exp) util.MemberWriter[*vpr.Method] {
		return util.FlatMap(util.SequenceWriters(append(append([]util.MemberWriter[vpr.Exp]{}, vResultPosts...), mapSlice(x.Posts, ctx.Postcondition)...)), func(posts []vpr.Exp) util.MemberWriter[*vpr.Method] {
			return util.FlatMap(measures(x.TerminationMeasures, ctx), func(measures []vpr.Exp) util.MemberWriter[*vpr.Method] {
				var vBody util.MemberWriter[rt.Option[*vpr.Seqn]]
				if b := x.Body; b != nil {
					block := util.MemberBlock(util.FlatMap(vResultInit, func(init *vpr.Seqn) util.CodeWriter[vpr.Stmt] {
						return util.Map(ctx.Statement(b), func(core vpr.Stmt) vpr.Stmt {
							return util.Seqn([]vpr.Stmt{init, core}, pos, info, errT)
						})
					}))
					vBody = util.Map(block, rt.Some[*vpr.Seqn])
				} else {
					vBody = util.UnitWriter[util.MemberKind](rt.None[*vpr.Seqn]())
				}
				return util.Map(vBody, func(body rt.Option[*vpr.Seqn]) *vpr.Method {
					annotatedInfo := attachAnnotations(x.BackendAnnotations, info)
					return vpr.NewMethod(x.Name.Name, vArgs, vResults, append(append([]vpr.Exp{}, pres...), measures...), posts, body, pos, annotatedInfo, errT)
				})
			})
		})
	})
}

// ---- helpers shared by the default encodings -------------------------------------------------------

// newEncodingBase is the trait body of Encoding, dispatching virtual calls to self.
func newEncodingBase(self combinators.TypeEncoding) combinators.Encoding {
	return &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: self}}
}

// fullContext returns the translator context behind the consumer-side view of package combinators.
func fullContext(ctx combinators.Context) context.Context {
	return any(ctx).(context.Context)
}

// metaOf unpacks Scala `val (pos, info, errT) = n.vprMeta`.
func metaOf(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	meta := in.Meta(n)
	return meta.Position, meta.Info, meta.ErrorTrafo
}

func mapSlice[A, B any](xs []A, f func(A) B) []B {
	out := make([]B, len(xs))
	for i, x := range xs {
		out[i] = f(x)
	}
	return out
}

// parameters returns the declarations and the precondition extensions of the receiver, if there is
// one, and the arguments. As in defaults/DefaultMethodEncoding.scala, DefaultPureMethodEncoding.scala
// and DefaultPredicateEncoding.scala, the receiver is encoded completely (vRecv, vRecvPres) before the
// arguments (vArgs, vArgPres).
func parameters(receiver *in.ParameterIn, args []*in.ParameterIn, ctx context.Context) ([]*vpr.LocalVarDecl, []util.MemberWriter[vpr.Exp]) {
	var vRecv []*vpr.LocalVarDecl
	var vRecvPres []util.MemberWriter[vpr.Exp]
	if receiver != nil {
		vRecv = variables([]*in.ParameterIn{receiver}, ctx)
		vRecvPres = varPreconditions([]*in.ParameterIn{receiver}, ctx)
	}
	vArgs := variables(args, ctx)
	vArgPres := varPreconditions(args, ctx)
	return append(vRecv, vArgs...), append(vRecvPres, vArgPres...)
}

func variables[V in.BodyVar](vars []V, ctx context.Context) []*vpr.LocalVarDecl {
	return mapSlice(vars, func(v V) *vpr.LocalVarDecl { return ctx.Variable(v) })
}

// varPreconditions is Scala `args.flatMap(ctx.varPrecondition)`.
func varPreconditions(args []*in.ParameterIn, ctx context.Context) []util.MemberWriter[vpr.Exp] {
	var out []util.MemberWriter[vpr.Exp]
	for _, arg := range args {
		if w, ok := ctx.VarPrecondition(arg); ok {
			out = append(out, w)
		}
	}
	return out
}

// varPostconditions is Scala `results.flatMap(ctx.varPostcondition)`.
func varPostconditions(results []*in.ParameterOut, ctx context.Context) []util.MemberWriter[vpr.Exp] {
	var out []util.MemberWriter[vpr.Exp]
	for _, res := range results {
		if w, ok := ctx.VarPostcondition(res); ok {
			out = append(out, w)
		}
	}
	return out
}

// measures is Scala `sequence(terminationMeasures.map(e => pure(ctx.assertion(e))(ctx)))`.
func measures(ms []in.TerminationMeasure, ctx context.Context) util.MemberWriter[[]vpr.Exp] {
	return util.SequenceWriters(mapSlice(ms, func(m in.TerminationMeasure) util.MemberWriter[vpr.Exp] {
		return util.MemberPure(ctx.Assertion(m))
	}))
}

// attachAnnotations is VprInfo.attachAnnotations on the annotation pointers stored in the AST.
func attachAnnotations(annotations []*gobrautil.BackendAnnotation, info vpr.Info) vpr.Info {
	return util.AttachAnnotations(mapSlice(annotations, func(a *gobrautil.BackendAnnotation) gobrautil.BackendAnnotation { return *a }), info)
}

// combineSpec combines the parts of a callable in source order. Measures are appended to the preconditions.
func combineSpec[B, R any](
	pres, posts, measures util.MemberWriter[[]vpr.Exp],
	body util.MemberWriter[B],
	build func(pres, posts []vpr.Exp, body B) R,
) util.MemberWriter[R] {
	return util.FlatMap(pres, func(vPres []vpr.Exp) util.MemberWriter[R] {
		return util.FlatMap(posts, func(vPosts []vpr.Exp) util.MemberWriter[R] {
			return util.FlatMap(measures, func(vMeasures []vpr.Exp) util.MemberWriter[R] {
				return util.Map(body, func(vBody B) R {
					return build(append(append([]vpr.Exp{}, vPres...), vMeasures...), vPosts, vBody)
				})
			})
		})
	})
}
