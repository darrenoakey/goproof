// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/defaults/DefaultPureMethodEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// The tuple type that Scala computes for several results is unreachable, because exactly one result is
// asserted directly before, and is not translated.

package defaults

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// DefaultPureMethodEncoding mirrors class DefaultPureMethodEncoding extends Encoding.
type DefaultPureMethodEncoding struct {
	combinators.Encoding
}

var _ combinators.Encoding = (*DefaultPureMethodEncoding)(nil)

func NewDefaultPureMethodEncoding() *DefaultPureMethodEncoding {
	e := &DefaultPureMethodEncoding{}
	e.Encoding = newEncodingBase(e)
	return e
}

func (e *DefaultPureMethodEncoding) Function(ctx combinators.Context) rt.PF[in.Member, util.MemberWriter[*vpr.Function]] {
	return func(m in.Member) (util.MemberWriter[*vpr.Function], bool) {
		switch x := m.(type) {
		case *in.PureMethod:
			return e.PureMethodDefault(x, ctx), true
		case *in.PureFunction:
			return e.PureFunctionDefault(x, ctx), true
		}
		return util.MemberWriter[*vpr.Function]{}, false
	}
}

func (*DefaultPureMethodEncoding) PureMethodDefault(meth *in.PureMethod, encCtx combinators.Context) util.MemberWriter[*vpr.Function] {
    if meth.ScopedSourcePureMarked(){
        f,known:=meth.ScopedSourcePureFields();if !known{panic(sourcePureEncodingUnavailable{})}
        return sourceEncodePureFunction(meth,func()string{return meth.Name.UniqueName},func()*in.ParameterIn{return meth.Receiver},f,meth.IsOpaque,encCtx)
    }
	return encodeFunction(meth, func() string { return meth.Name.UniqueName }, meth.Receiver, meth.Args, meth.Results, meth.Pres, meth.Posts,
		meth.TerminationMeasures, meth.BackendAnnotations, meth.Body, meth.IsOpaque, encCtx)
}

func (*DefaultPureMethodEncoding) PureFunctionDefault(fn *in.PureFunction, encCtx combinators.Context) util.MemberWriter[*vpr.Function] {
    if fn.ScopedSourcePureMarked(){
        f,known:=fn.ScopedSourcePureFields();if !known{panic(sourcePureEncodingUnavailable{})}
        return sourceEncodePureFunction(fn,func()string{return fn.Name.Name},nil,f,fn.IsOpaque,encCtx)
    }
	return encodeFunction(fn, func() string { return fn.Name.Name }, nil, fn.Args, fn.Results, fn.Pres, fn.Posts,
		fn.TerminationMeasures, fn.BackendAnnotations, fn.Body, fn.IsOpaque, encCtx)
}

// encodeFunction is the common body of pureMethodDefault and pureFunctionDefault. receiver is nil for functions.
func encodeFunction(
	src in.Member,
	name func() string,
	receiver *in.ParameterIn,
	args []*in.ParameterIn,
	results []*in.ParameterOut,
	pres, posts []in.Assertion,
	terminationMeasures []in.TerminationMeasure,
	backendAnnotations []*gobrautil.BackendAnnotation,
	body in.ExprOpt,
	isOpaque bool,
	encCtx combinators.Context,
) util.MemberWriter[*vpr.Function] {
	rt.Require(len(results) == 1, nil)
	ctx := fullContext(encCtx)

	pos, info, errT := metaOf(src)
	infoWithOpaque := util.MaybeAttachOpaque(info, isOpaque)

	vArgs, vArgPres := parameters(receiver, args, ctx)

	vResults := variables(results, ctx)
	vResultPosts := varPostconditions(results, ctx)
	rt.Assert(len(vResults) == 1, nil)
	resultType := vResults[0].Typ()

	// replaces the result variable by Silver's result expression
	fixResultvar := func(x vpr.Exp) vpr.Exp {
		pos, info, errT := x.Pos(), x.Info(), x.ErrT()
		return rt.As[vpr.Exp](x.Transform(func(n vpr.Node) (vpr.Node, bool) {
			if v, ok := n.(*vpr.LocalVar); ok && v.Name() == results[0].Id {
				return vpr.NewResult(resultType, pos, info, errT), true
			}
			return nil, false
		}, vpr.Traverse.Innermost()))
	}

	vPres := util.SequenceWriters(append(vArgPres, mapSlice(pres, ctx.Precondition)...))
	return util.FlatMap(vPres, func(encodedPres []vpr.Exp) util.MemberWriter[*vpr.Function] {
		vPosts := util.SequenceWriters(append(vResultPosts, mapSlice(posts, func(a in.Assertion) util.MemberWriter[vpr.Exp] {
			return util.Map(ctx.Postcondition(a), fixResultvar)
		})...))
		return util.FlatMap(vPosts, func(encodedPosts []vpr.Exp) util.MemberWriter[*vpr.Function] {
			vMeasures := measures(terminationMeasures, ctx)
			return util.FlatMap(vMeasures, func(encodedMeasures []vpr.Exp) util.MemberWriter[*vpr.Function] {
				vBody := util.UnitWriter[util.MemberKind](rt.None[vpr.Exp]())
				if body.Defined {
					vBody = util.Map(util.MemberPure(ctx.Expression(body.Value)), rt.Some[vpr.Exp])
				}
				return util.Map(vBody, func(encodedBody rt.Option[vpr.Exp]) *vpr.Function {
					annotatedInfo := attachAnnotations(backendAnnotations, infoWithOpaque)
					return vpr.NewFunction(name(), vArgs, resultType, append(append([]vpr.Exp{}, encodedPres...), encodedMeasures...), encodedPosts, encodedBody, pos, annotatedInfo, errT)
				})
			})
		})
	})
}
