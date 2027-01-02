// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/BuiltInEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Translation notes:
//   - Scala (member, ctx) tuples are comparable key structs over the member pointer and the context.
//   - Scala keys maps by (tag, Vector[Type]) and collects the generated Viper members in a Set, both
//     with structural equality. Types are compared with in.EqualTypes here, and translateOnce returns
//     the earlier result for an equal built-in member in the same Go context.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the translation uses the
//     full translator context behind it.
//   - Scala `assert` is rt.Assert (AssertionError); a non-exhaustive Scala match is rt.NewMatchError.
package typeless

import (
	"math/big"
	"slices"
	"strconv"
	"strings"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/frontend/info/base"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

type builtInMethodKey struct {
	member *in.BuiltInMethod
	ctx    context.Context
}

type builtInFunctionKey struct {
	member *in.BuiltInFunction
	ctx    context.Context
}

type builtInFPredicateKey struct {
	member *in.BuiltInFPredicate
	ctx    context.Context
}

type builtInMPredicateKey struct {
	member *in.BuiltInMPredicate
	ctx    context.Context
}

// builtInMemberEntry is an entry of Scala's Map[(BuiltInMemberTag, Vector[in.Type]), in.BuiltInMember].
type builtInMemberEntry struct {
	tag    base.BuiltInMemberTag
	args   []in.Type
	member in.BuiltInMember
}

// findBuiltInMember looks up (tag, args). As in a Scala Map, the last entry added for a key wins.
func findBuiltInMember(entries []builtInMemberEntry, tag base.BuiltInMemberTag, args []in.Type) (in.BuiltInMember, bool) {
	for i := len(entries) - 1; i >= 0; i-- {
		if entries[i].tag == tag && slices.EqualFunc(entries[i].args, args, in.EqualTypes) {
			return entries[i].member, true
		}
	}
	return nil, false
}

// builtInTranslation records the 'regular' member and the Viper member of a built-in member.
type builtInTranslation struct {
	member  in.BuiltInMember
	ctx     context.Context
	regular in.Member
	encoded vpr.Member
}

// equalBuiltInMembers is Scala `==` on the BuiltInMember case classes.
func equalBuiltInMembers(a, b in.BuiltInMember) bool {
	return a.GetTag() == b.GetTag() &&
		equalProxies(a.GetProxy(), b.GetProxy()) &&
		slices.EqualFunc(builtInReceiverT(a), builtInReceiverT(b), in.EqualTypes) &&
		slices.EqualFunc(a.GetArgsT(), b.GetArgsT(), in.EqualTypes)
}

func equalProxies(a, b in.Proxy) bool {
	if a.GetName() != b.GetName() {
		return false
	}
	ma, aIsMember := a.(in.MemberProxy)
	mb, bIsMember := b.(in.MemberProxy)
	return aIsMember == bIsMember && (!aIsMember || ma.GetUniqueName() == mb.GetUniqueName())
}

// builtInReceiverT returns the receiver type of a built-in method or mpredicate, and nil otherwise.
func builtInReceiverT(x in.BuiltInMember) []in.Type {
	switch x := x.(type) {
	case *in.BuiltInMethod:
		return []in.Type{x.ReceiverT}
	case *in.BuiltInMPredicate:
		return []in.Type{x.ReceiverT}
	}
	return nil
}

// translateOnce preserves the generator's (member, context) key while also
// recognizing structurally equal built-in members in the same Go context.
func translateOnce[R in.Member](e *BuiltInEncoding, x in.BuiltInMember, ctx context.Context, translate func() (R, vpr.Member)) (R, []vpr.Member) {
	for _, t := range e.translations {
		if t.ctx == ctx && equalBuiltInMembers(t.member, x) {
			return t.regular.(R), []vpr.Member{t.encoded}
		}
	}
	regular, encoded := translate()
	e.translations = append(e.translations, builtInTranslation{member: x, ctx: ctx, regular: regular, encoded: encoded})
	return regular, []vpr.Member{encoded}
}

// builtInContext returns the full translator context behind an encoding hook.
func builtInContext(ctx combinators.Context) context.Context {
	return any(ctx).(context.Context)
}

var _ combinators.Encoding = (*BuiltInEncoding)(nil)

// BuiltInEncoding encodes built-in members by translating them to 'regular' members and calling the
// corresponding encoding.
type BuiltInEncoding struct {
	combinators.Encoding

	// the implementation uses 4 distinct generators (instead of a single one) such that the exposed
	// methods (i.e. method, function, fpredicate, and mpredicate) can return the translated 'regular' member.
	methodGenerator     util.PrimitiveGenerator[builtInMethodKey, in.MethodMember]
	functionGenerator   util.PrimitiveGenerator[builtInFunctionKey, in.FunctionMember]
	fPredicateGenerator util.PrimitiveGenerator[builtInFPredicateKey, *in.FPredicate]
	mPredicateGenerator util.PrimitiveGenerator[builtInMPredicateKey, *in.MPredicate]

	// additionalMembers stores all members that are not part of the lookup table but have been created
	// because of a dependency of other built-in members
	additionalMembers []builtInMemberEntry

	// translations stores the translated built-in members, see translateOnce
	translations []builtInTranslation
}

// NewBuiltInEncoding mirrors `new BuiltInEncoding`.
func NewBuiltInEncoding() *BuiltInEncoding {
	e := &BuiltInEncoding{}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}

	e.methodGenerator = util.NewSimpleGenerator(func(k builtInMethodKey) (in.MethodMember, []vpr.Member) {
		return translateOnce(e, k.member, k.ctx, func() (in.MethodMember, vpr.Member) {
			switch meth := e.translateMethod(k.member, k.ctx).(type) {
			case *in.Method:
				return meth, k.ctx.Method(meth).Res
			case *in.PureMethod:
				return meth, k.ctx.Function(meth).Res
			default:
				panic(rt.NewMatchError(meth))
			}
		})
	})

	e.functionGenerator = util.NewSimpleGenerator(func(k builtInFunctionKey) (in.FunctionMember, []vpr.Member) {
		return translateOnce(e, k.member, k.ctx, func() (in.FunctionMember, vpr.Member) {
			switch fn := e.translateFunction(k.member, k.ctx).(type) {
			case *in.Function:
				return fn, k.ctx.Method(fn).Res
			case *in.PureFunction:
				return fn, k.ctx.Function(fn).Res
			default:
				panic(rt.NewMatchError(fn))
			}
		})
	})

	e.fPredicateGenerator = util.NewSimpleGenerator(func(k builtInFPredicateKey) (*in.FPredicate, []vpr.Member) {
		return translateOnce(e, k.member, k.ctx, func() (*in.FPredicate, vpr.Member) {
			pred := e.translateFPredicate(k.member)
			return pred, k.ctx.Predicate(pred).Res
		})
	})

	e.mPredicateGenerator = util.NewSimpleGenerator(func(k builtInMPredicateKey) (*in.MPredicate, []vpr.Member) {
		return translateOnce(e, k.member, k.ctx, func() (*in.MPredicate, vpr.Member) {
			pred := e.translateMPredicate(k.member)
			return pred, k.ctx.Predicate(pred).Res
		})
	})

	return e
}

// Finalize emits the members generated for built-in members.
func (e *BuiltInEncoding) Finalize(addMemberFn func(vpr.Member)) {
	e.methodGenerator.Finalize(addMemberFn)
	e.functionGenerator.Finalize(addMemberFn)
	e.fPredicateGenerator.Finalize(addMemberFn)
	e.mPredicateGenerator.Finalize(addMemberFn)
}

// Member encodes built-in members. The resulting Viper members are added through Finalize.
func (e *BuiltInEncoding) Member(hookCtx combinators.Context) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]] {
	ctx := builtInContext(hookCtx)
	return func(m in.Member) (util.MemberWriter[[]vpr.Member], bool) {
		x, ok := m.(in.BuiltInMember)
		if !ok {
			return util.MemberWriter[[]vpr.Member]{}, false
		}
		e.builtInMember(x, ctx)
        if util.ScopedSourceMemberWriterContext(ctx){return util.SourceMemberEmptyWriter(),true}
		return util.UnitWriter[util.MemberKind]([]vpr.Member{}), true
	}
}

func (e *BuiltInEncoding) builtInMember(x in.BuiltInMember, ctx context.Context) in.Member {
	switch x := x.(type) {
	case *in.BuiltInMethod:
		return e.methodGenerator.Apply(builtInMethodKey{x, ctx})
	case *in.BuiltInFunction:
		return e.functionGenerator.Apply(builtInFunctionKey{x, ctx})
	case *in.BuiltInFPredicate:
		return e.fPredicateGenerator.Apply(builtInFPredicateKey{x, ctx})
	case *in.BuiltInMPredicate:
		return e.mPredicateGenerator.Apply(builtInMPredicateKey{x, ctx})
	default:
		panic(rt.NewMatchError(x))
	}
}

// BuiltInMethod returns the declaration of a built-in method.
func (e *BuiltInEncoding) BuiltInMethod(hookCtx combinators.Context) rt.PF[*in.BuiltInMethod, in.MethodMember] {
	ctx := builtInContext(hookCtx)
	return func(x *in.BuiltInMethod) (in.MethodMember, bool) {
		return e.methodGenerator.Apply(builtInMethodKey{x, ctx}), true
	}
}

// BuiltInFunction returns the declaration of a built-in function.
func (e *BuiltInEncoding) BuiltInFunction(hookCtx combinators.Context) rt.PF[*in.BuiltInFunction, in.FunctionMember] {
	ctx := builtInContext(hookCtx)
	return func(x *in.BuiltInFunction) (in.FunctionMember, bool) {
		return e.functionGenerator.Apply(builtInFunctionKey{x, ctx}), true
	}
}

// BuiltInFPredicate returns the declaration of a built-in fpredicate.
func (e *BuiltInEncoding) BuiltInFPredicate(hookCtx combinators.Context) rt.PF[*in.BuiltInFPredicate, *in.FPredicate] {
	ctx := builtInContext(hookCtx)
	return func(x *in.BuiltInFPredicate) (*in.FPredicate, bool) {
		return e.fPredicateGenerator.Apply(builtInFPredicateKey{x, ctx}), true
	}
}

// BuiltInMPredicate returns the declaration of a built-in mpredicate.
func (e *BuiltInEncoding) BuiltInMPredicate(hookCtx combinators.Context) rt.PF[*in.BuiltInMPredicate, *in.MPredicate] {
	ctx := builtInContext(hookCtx)
	return func(x *in.BuiltInMPredicate) (*in.MPredicate, bool) {
		return e.mPredicateGenerator.Apply(builtInMPredicateKey{x, ctx}), true
	}
}

// getOrGenerateMethod returns an already existing proxy for a tag or otherwise creates a new proxy and
// the corresponding member.
func (e *BuiltInEncoding) getOrGenerateMethod(tag base.BuiltInMethodTag, recv in.Type, args []in.Type, src reporting.ParserInfo, ctx context.Context) *in.MethodProxy {
	create := func() *in.BuiltInMethod {
		proxy := in.NewMethodProxy(tag.Identifier(), freshNameForTag(tag, ctx), src)
		return in.NewBuiltInMethod(recv, tag, proxy, args, src)
	}
	return getOrGenerate(e, tag, []in.Type{recv}, create, ctx).Name
}

// getOrGenerateFunction returns an already existing proxy for a tag or otherwise creates a new proxy and
// the corresponding member. It is unused in the Scala source as well (@unused).
func (e *BuiltInEncoding) getOrGenerateFunction(tag base.BuiltInFunctionTag, args []in.Type, src reporting.ParserInfo, ctx context.Context) *in.FunctionProxy {
	create := func() *in.BuiltInFunction {
		proxy := in.NewFunctionProxy(freshNameForTag(tag, ctx), src)
		return in.NewBuiltInFunction(tag, proxy, args, src)
	}
	return getOrGenerate(e, tag, args, create, ctx).Name
}

// getOrGenerateFPredicate returns an already existing proxy for a tag or otherwise creates a new proxy and
// the corresponding member.
func (e *BuiltInEncoding) getOrGenerateFPredicate(tag base.BuiltInFPredicateTag, args []in.Type, src reporting.ParserInfo, ctx context.Context) *in.FPredicateProxy {
	create := func() *in.BuiltInFPredicate {
		proxy := in.NewFPredicateProxy(freshNameForTag(tag, ctx), src)
		return in.NewBuiltInFPredicate(tag, proxy, args, src)
	}
	return getOrGenerate(e, tag, args, create, ctx).Name
}

// getOrGenerateMPredicate returns an already existing proxy for a tag or otherwise creates a new proxy and
// the corresponding member.
func (e *BuiltInEncoding) getOrGenerateMPredicate(tag base.BuiltInMPredicateTag, recv in.Type, args []in.Type, src reporting.ParserInfo, ctx context.Context) *in.MPredicateProxy {
	create := func() *in.BuiltInMPredicate {
		proxy := in.NewMPredicateProxy(tag.Identifier(), freshNameForTag(tag, ctx), src)
		return in.NewBuiltInMPredicate(recv, tag, proxy, args, src)
	}
	return getOrGenerate(e, tag, []in.Type{recv}, create, ctx).Name
}

// getOrGenerate is the generic method to retrieve a built-in member or generate a new one in case it does
// not exist yet. createMember creates a new member (without encoding it).
func getOrGenerate[M in.BuiltInMember](e *BuiltInEncoding, tag base.BuiltInMemberTag, args []in.Type, createMember func() M, ctx context.Context) M {
	// Scala: (lookupTableMembers(ctx) ++ additionalMembers), i.e. additional members take precedence
	if m, ok := findBuiltInMember(e.additionalMembers, tag, args); ok {
		return m.(M)
	}
	if m, ok := findBuiltInMember(e.lookupTableMembers(ctx), tag, args); ok {
		return m.(M)
	}

	m := createMember()
	e.additionalMembers = append(e.additionalMembers, builtInMemberEntry{tag, args, m})
	// encode member:
	e.builtInMember(m, ctx)
	return m
}

// lookupTableMembers returns all built-in members stored in the lookup table.
// The Scala comment states that the map is cached, but the source creates a new cachedComputation on
// every call, so it is recomputed every time; the lookup table cannot be modified, so the result is the same.
func (e *BuiltInEncoding) lookupTableMembers(ctx context.Context) []builtInMemberEntry {
	table := ctx.Table()
	var res []builtInMemberEntry
	for _, m := range table.GetMethods() {
		if p, ok := m.(*in.BuiltInMethod); ok {
			res = append(res, builtInMemberEntry{p.Tag, []in.Type{p.ReceiverT}, p})
		}
	}
	for _, m := range table.GetFunctions() {
		if f, ok := m.(*in.BuiltInFunction); ok {
			res = append(res, builtInMemberEntry{f.Tag, f.ArgsT, f})
		}
	}
	for _, m := range table.GetFPredicates() {
		if f, ok := m.(*in.BuiltInFPredicate); ok {
			res = append(res, builtInMemberEntry{f.Tag, f.ArgsT, f})
		}
	}
	for _, m := range table.GetMPredicates() {
		if p, ok := m.(*in.BuiltInMPredicate); ok {
			res = append(res, builtInMemberEntry{p.Tag, []in.Type{p.ReceiverT}, p})
		}
	}
	return res
}

func freshNameForTag(tag base.BuiltInMemberTag, ctx context.Context) string {
	identifier := tag.Identifier()
	fresh, ok := ctx.FreshNames().Next()
	if !ok {
		panic(rt.NewNoSuchElementException("next on empty iterator"))
	}
	return names.BuiltInMember + "_" + identifier + "_" + fresh
}

//
// Translation functions that translate a built-in member to a 'regular' member.
// This 'regular' member is then encoded as if it is a user-provided member.
//

func (e *BuiltInEncoding) translateMethod(x *in.BuiltInMethod, ctx context.Context) in.MethodMember {
	src := x.Info
	if recv, ok := x.ReceiverT.(*in.ChannelT); ok {
		if x.Tag == base.BufferSizeMethodTag {
			// requires acc(c.IsChannel(), _)
			// pure func (c chan T).BufferSize() (k Int)
			rt.Assert(recv.GetAddressability() == theory.InParameter, nil)
			recvParam := in.NewParameterIn("c", recv, src)
			kParam := in.NewParameterOut("k", intT(theory.OutParameter), src)
			isChannelInst := e.builtInMPredAccessible(base.IsChannelMPredTag, recvParam, nil, src, ctx)
			pres := []in.Assertion{
				in.NewAccess(isChannelInst, in.NewWildcardPerm(src), src),
			}
			return in.NewPureMethod(recvParam, x.Name, nil, []*in.ParameterOut{kParam}, pres, nil, nil, nil, in.ExprOpt{}, false, src)
		}

		if tag, ok := x.Tag.(base.ChannelInvariantMethodTag); ok {
			// requires acc(c.[chanPredicateTag](), _)
			// pure func (c chan T).[tag.identifier] (res [returnType])
			//
			// where
			//   - chanPredicateTag is either SendChannel or RecvChannel
			//   - returnType is either pred(T) or pred()
			rt.Assert(recv.GetAddressability() == theory.InParameter, nil)
			recvParam := in.NewParameterIn("c", recv, src)
			var resType *in.PredT
			if tag == base.SendGotPermMethodTag || tag == base.RecvGivenPermMethodTag {
				resType = in.NewPredT(nil, theory.OutParameter) // pred()
			} else {
				resType = in.NewPredT([]in.Type{recv.Elem}, theory.OutParameter) // pred(T)
			}
			resParam := in.NewParameterOut("res", resType.WithAddressability(theory.OutParameter), src)
			var chanPredicateTag base.BuiltInMPredicateTag
			switch tag.(type) {
			case base.SendPermMethodTag:
				chanPredicateTag = base.SendChannelMPredTag
			case base.RecvPermMethodTag:
				chanPredicateTag = base.RecvChannelMPredTag
			default:
				panic(rt.NewMatchError(tag))
			}
			chanPredicate := e.builtInMPredAccessible(chanPredicateTag, recvParam, nil, src, ctx)
			pres := []in.Assertion{
				in.NewAccess(chanPredicate, in.NewWildcardPerm(src), src),
			}
			return in.NewPureMethod(recvParam, x.Name, nil, []*in.ParameterOut{resParam}, pres, nil, nil, nil, in.ExprOpt{}, false, src)
		}

		switch x.Tag {
		case base.InitChannelMethodTag:
			// requires c.IsChannel()
			// requires c.BufferSize() > 0 ==> (B == pred_true{})
			// ensures c.SendChannel() && c.RecvChannel()
			// ensures c.SendGivenPerm() == A && c.SendGotPerm() == B
			// ensures c.RecvGivenPerm() == B && c.RecvGotPerm() == A
			// decreases _
			// ghost func (c chan T).Init(A pred(T), B pred())
			//
			// note that B is only of type pred() instead of pred(T) as long as we cannot deal with view shifts in Gobra.
			// as soon as we can, the third precondition can be changed to `[v] ((A(v) && C()) ==> (B(v) && D(v)))`
			rt.Assert(recv.GetAddressability() == theory.InParameter, nil)
			recvParam := in.NewParameterIn("c", recv, src)
			predTType := in.NewPredT([]in.Type{recv.Elem}, theory.InParameter) // pred(T)
			predType := in.NewPredT(nil, theory.InParameter)                   // pred()
			aParam := in.NewParameterIn("A", predTType, src)
			bParam := in.NewParameterIn("B", predType, src)
			isChannelInst := e.builtInMPredAccessible(base.IsChannelMPredTag, recvParam, nil, src, ctx)
			bufferSizeType := intT(theory.InParameter)
			bufferSizeCall := e.builtInPureMethodCall(base.BufferSizeMethodTag, recvParam, nil, bufferSizeType, src, ctx)
			var predTrueProxy in.PredicateProxy = e.getOrGenerateFPredicate(base.PredTrueFPredTag, nil, src, ctx)
			predTrueConstr := in.NewPredicateConstructor(predTrueProxy, predType, nil, src) // pred_true{}
			bufferedImpl := in.NewImplication(
				in.NewGreaterCmp(bufferSizeCall, intLit(0, src), src),
				in.NewExprAssertion(in.NewEqCmp(bParam, predTrueConstr, src), src),
				src,
			)
			pres := []in.Assertion{
				in.NewAccess(isChannelInst, in.NewFullPerm(src), src),
				bufferedImpl,
			}
			sendChannelInst := e.builtInMPredAccessible(base.SendChannelMPredTag, recvParam, nil, src, ctx)
			recvChannelInst := e.builtInMPredAccessible(base.RecvChannelMPredTag, recvParam, nil, src, ctx)
			sendAndRecvChannel := in.NewSepAnd(
				in.NewAccess(sendChannelInst, in.NewFullPerm(src), src),
				in.NewAccess(recvChannelInst, in.NewFullPerm(src), src),
				src,
			)
			sendGivenPermCall := e.builtInPureMethodCall(base.SendGivenPermMethodTag, recvParam, nil, predTType, src, ctx)
			sendGivenPermEq := in.NewEqCmp(sendGivenPermCall, aParam, src)
			sendGotPermCall := e.builtInPureMethodCall(base.SendGotPermMethodTag, recvParam, nil, predType, src, ctx)
			sendGotPermEq := in.NewEqCmp(sendGotPermCall, bParam, src)
			sendChannelInvEq := in.NewAnd(sendGivenPermEq, sendGotPermEq, src)
			recvGivenPermCall := e.builtInPureMethodCall(base.RecvGivenPermMethodTag, recvParam, nil, predType, src, ctx)
			recvGivenPermEq := in.NewEqCmp(recvGivenPermCall, bParam, src)
			recvGotPermCall := e.builtInPureMethodCall(base.RecvGotPermMethodTag, recvParam, nil, predTType, src, ctx)
			recvGotPermEq := in.NewEqCmp(recvGotPermCall, aParam, src)
			recvChannelInvEq := in.NewAnd(recvGivenPermEq, recvGotPermEq, src)
			posts := []in.Assertion{
				sendAndRecvChannel,
				in.NewExprAssertion(sendChannelInvEq, src),
				in.NewExprAssertion(recvChannelInvEq, src),
			}
			measures := []in.TerminationMeasure{in.NewNonItfMethodWildcardMeasure(in.ExprOpt{}, src)}
			return in.NewMethod(recvParam, x.Name, []*in.ParameterIn{aParam, bParam}, nil, pres, posts, measures, nil, nil, src)

		case base.CreateDebtChannelMethodTag:
			// requires dividend >= 0
			// requires divisor > 0
			// requires acc(c.SendChannel(), dividend/divisor /* p */)
			// ensures c.ClosureDebt(P, dividend, divisor /* p */) && c.Token(P)
			// ghost func (c chan T) CreateDebt(dividend int, divisor int /* p perm */, P pred())
			rt.Assert(recv.GetAddressability() == theory.InParameter, nil)
			recvParam := in.NewParameterIn("c", recv, src)
			dividendParam := in.NewParameterIn("dividend", intT(theory.InParameter), src)
			divisorParam := in.NewParameterIn("divisor", intT(theory.InParameter), src)
			// val permissionAmountParam = in.Parameter.In("p", in.PermissionT(Addressability.inParameter))(src)
			predicateParam := in.NewParameterIn("P", in.NewPredT(nil, theory.InParameter), src)
			sendChannelInst := e.builtInMPredAccessible(base.SendChannelMPredTag, recvParam, nil, src, ctx)
			pres := []in.Assertion{
				in.NewExprAssertion(in.NewAtLeastCmp(dividendParam, intLit(0, src), src), src),
				in.NewExprAssertion(in.NewGreaterCmp(divisorParam, intLit(0, src), src), src),
				in.NewAccess(sendChannelInst, in.NewFractionalPerm(dividendParam, divisorParam, src), src),
				// in.Access(sendChannelInst, permissionAmountParam)(src)
			}
			closureDebtArgs := []in.Expr{predicateParam, dividendParam, divisorParam /* permissionAmountParam */}
			closureDebtInst := e.builtInMPredAccessible(base.ClosureDebtMPredTag, recvParam, closureDebtArgs, src, ctx)
			tokenInst := e.builtInMPredAccessible(base.TokenMPredTag, recvParam, []in.Expr{predicateParam}, src, ctx)
			posts := []in.Assertion{
				in.NewAccess(closureDebtInst, in.NewFullPerm(src), src),
				in.NewAccess(tokenInst, in.NewFullPerm(src), src),
			}
			args := []*in.ParameterIn{dividendParam, divisorParam /* permissionAmountParam */, predicateParam}
			return in.NewMethod(recvParam, x.Name, args, nil, pres, posts, nil, nil, nil, src)

		case base.RedeemChannelMethodTag:
			// requires c.Token(P) && acc(c.Closed(), _)
			// ensures c.Closed() && P()
			// ghost func (c chan T) Redeem(P pred())
			//
			// note that c.Closed() is duplicable and thus full permission can be ensured
			rt.Assert(recv.GetAddressability() == theory.InParameter, nil)
			recvParam := in.NewParameterIn("c", recv, src)
			predicateParam := in.NewParameterIn("P", in.NewPredT(nil, theory.InParameter), src)
			tokenInst := e.builtInMPredAccessible(base.TokenMPredTag, recvParam, []in.Expr{predicateParam}, src, ctx)
			closedInst := e.builtInMPredAccessible(base.ClosedMPredTag, recvParam, nil, src, ctx)
			pres := []in.Assertion{
				in.NewAccess(tokenInst, in.NewFullPerm(src), src),
				in.NewAccess(closedInst, in.NewWildcardPerm(src), src),
			}
			posts := []in.Assertion{
				in.NewAccess(closedInst, in.NewFullPerm(src), src),
				in.NewAccess(in.NewAccessiblePredExpr(in.NewPredExprInstance(predicateParam, nil, src)), in.NewFullPerm(src), src),
			}
			return in.NewMethod(recvParam, x.Name, []*in.ParameterIn{predicateParam}, nil, pres, posts, nil, nil, nil, src)
		}
	}

	gobrautil.Violation("no method generation defined for tag " + x.Tag.Name() + " and receiver " + x.ReceiverT.String())
	return nil
}

func (e *BuiltInEncoding) translateFunction(x *in.BuiltInFunction, ctx context.Context) in.FunctionMember {
	src := x.Info

	varCount := 0
	freshBoundVar := func() *in.BoundVar {
		varCount++
		return in.NewBoundVar("i"+strconv.Itoa(varCount), intT(theory.BoundVariable), src)
	}

	inRange := func(exp, lower, upper in.Expr) in.Expr {
		return in.NewAnd(
			in.NewAtLeastCmp(exp, lower, src),
			in.NewLessCmp(exp, upper, src),
			src,
		)
	}

	quantify := func(trigger func(*in.BoundVar) []*in.Trigger, rng func(*in.BoundVar) in.Expr, body func(*in.BoundVar) in.Assertion) in.Assertion {
		i := freshBoundVar()
		return in.NewSepForall([]*in.BoundVar{i}, trigger(i), in.NewImplication(rng(i), body(i), src), src)
	}

	// The three helpers below factor out expressions that the Scala source repeats inline.

	// indexTrigger is { i => Vector(in.Trigger(Vector(in.Ref(in.IndexedExp(slice, i, typ)(src))(src)))(src)) }
	indexTrigger := func(slice in.Expr, typ in.Type) func(*in.BoundVar) []*in.Trigger {
		return func(i *in.BoundVar) []*in.Trigger {
			return []*in.Trigger{in.NewTrigger([]in.TriggerExpr{in.RefOf(in.NewIndexedExp(slice, i, typ, src), src)}, src)}
		}
	}
	// zeroToLen is { i => inRange(i, in.IntLit(0)(src), in.Length(slice)(src)) }
	zeroToLen := func(slice in.Expr) func(*in.BoundVar) in.Expr {
		return func(i *in.BoundVar) in.Expr { return inRange(i, intLit(0, src), in.NewLength(slice, src)) }
	}
	// indexAccess is { i => in.Access(in.Accessible.Address(in.IndexedExp(slice, i, typ)(src)), perm)(src) }
	indexAccess := func(slice in.Expr, typ in.Type, perm in.Expr) func(*in.BoundVar) in.Assertion {
		return func(i *in.BoundVar) in.Assertion {
			return in.NewAccess(in.NewAccessibleAddress(in.NewIndexedExp(slice, i, typ, src)), perm, src)
		}
	}

	accessSlice := func(sliceExpr, perm in.Expr) in.Assertion {
		typ := sliceExpr.GetTyp()
		return quantify(indexTrigger(sliceExpr, typ), zeroToLen(sliceExpr), indexAccess(sliceExpr, typ, perm))
	}

	ghostEq := func(l, r in.Expr) in.Assertion {
		return in.NewExprAssertion(in.NewGhostEqCmp(l, r, src), src)
	}

	switch {
	case x.Tag == base.InvariantFunctionTag:
		params := []*in.ParameterIn{
			in.NewParameterIn("arg", in.NewPredT(nil, theory.Exclusive), src),
		}
		out := []*in.ParameterOut{
			in.NewParameterOut("res", in.NewBoolT(theory.Exclusive), src),
		}
		return in.NewPureFunction(
			x.Name,
			params,
			out,
			nil,
			nil,
			[]in.TerminationMeasure{in.NewNonItfTupleTerminationMeasure(nil, in.ExprOpt{}, src)},
			nil,
			in.ExprOpt{},
			false,
			src,
		)

	case x.Tag == base.CloseFunctionTag && len(x.ArgsT) == 4:
		// requires dividend >= 0
		// requires divisor > 0
		// requires acc(c.SendChannel(), dividend/divisor /* p */) && c.ClosureDebt(P, divisor - dividend, divisor /* 1-p */) && P()
		// ensures c.Closed()
		// func close(c chan T, ghost dividend int, divisor int /* p perm */, P pred())
		channelT, dividendT, divisorT /* permissionAmountT */, predicateT := x.ArgsT[0], x.ArgsT[1], x.ArgsT[2], x.ArgsT[3]
		rt.Assert(channelT.GetAddressability() == theory.InParameter, nil)
		channelParam := in.NewParameterIn("c", channelT, src)
		rt.Assert(dividendT.GetAddressability() == theory.InParameter, nil)
		dividendParam := in.NewParameterIn("dividend", dividendT, src)
		rt.Assert(divisorT.GetAddressability() == theory.InParameter, nil)
		divisorParam := in.NewParameterIn("divisor", divisorT, src)
		// assert(permissionAmountT.addressability == Addressability.inParameter)
		// val permissionAmountParam = in.Parameter.In("p", permissionAmountT)(src)
		predicateParam := in.NewParameterIn("P", predicateT, src)
		args := []*in.ParameterIn{channelParam, dividendParam, divisorParam /* permissionAmountParam */, predicateParam}
		sendChannelInst := e.builtInMPredAccessible(base.SendChannelMPredTag, channelParam, nil, src, ctx)
		closureDebtArgs := []in.Expr{
			predicateParam,
			in.NewSub(divisorParam, dividendParam, src),
			divisorParam,
			// in.Sub(in.IntLit(1)(src), permissionAmountParam)(src)
		}
		closureDebtInst := e.builtInMPredAccessible(base.ClosureDebtMPredTag, channelParam, closureDebtArgs, src, ctx)
		pres := []in.Assertion{
			in.NewExprAssertion(in.NewAtLeastCmp(dividendParam, intLit(0, src), src), src),
			in.NewExprAssertion(in.NewGreaterCmp(divisorParam, intLit(0, src), src), src),
			in.NewAccess(sendChannelInst, in.NewFractionalPerm(dividendParam, divisorParam, src), src),
			// in.Access(sendChannelInst, permissionAmountParam)(src),
			in.NewAccess(closureDebtInst, in.NewFullPerm(src), src),
			in.NewAccess(in.NewAccessiblePredExpr(in.NewPredExprInstance(predicateParam, nil, src)), in.NewFullPerm(src), src),
		}
		closedInst := e.builtInMPredAccessible(base.ClosedMPredTag, channelParam, nil, src, ctx)
		posts := []in.Assertion{
			in.NewAccess(closedInst, in.NewFullPerm(src), src),
		}

		return in.NewFunction(x.Name, args, nil, pres, posts, nil, nil, nil, src)

	// João, 18/08/2021:
	//  The spec for `append` currently does not allow the first and second non-ghost arguments to be the same. The go
	//  spec however allows that to happen and the behavior is well-defined for those cases (in particular, the result
	//  of appending two slices is independent of whether they overlap). I did not change the spec to reflect this change
	//  at the moment to avoid surprises in the performance of Gobra when checking the VerifiedSCION codebase. I do expect
	//  to change that at a later point.
	case x.Tag == base.AppendFunctionTag && len(x.ArgsT) == 3 && isPermissionType(x.ArgsT[0]):
		// requires p > 0
		// requires forall i int :: { &dst[i] } 0 <= i && i < len(dst) ==> acc(&dst[i])
		// requires forall i int :: { &src[i] } 0 <= i && i < len(src) ==> acc(&src[i], p)
		// ensures len(res) == len(dst) + len(src)
		// ensures forall i int :: { &res[i] } 0 <= i && i < len(res) ==> acc(&res[i])
		// ensures forall i int :: { &src[i] } 0 <= i && i < len(src) ==> acc(&src[i], p)
		// ensures forall i int :: { &src[i] } 0 <= i && i < len(src) ==> src[i] === old(src[i])
		// ensures forall i int :: { &res[i] } 0 <= i && i < len(dst) ==> res[i] === old(dst[i])
		// ensures forall i int :: { &res[i] } len(dst) <= i && i < len(res) ==> res[i] === src[i - len(dst)]
		dst := x.ArgsT[1]
		elemType := underlyingSliceT(dst, ctx).Elems.WithAddressability(theory.SliceLookup)

		sliceType := in.NewSliceT(elemType, theory.InParameter)

		// parameters
		sliceParam := in.NewParameterIn("slice", sliceType, src)
		pParam := in.NewParameterIn("p", in.NewPermissionT(theory.Exclusive), src)
		variadicParam := in.NewParameterIn("elems", sliceType, src)
		args := []*in.ParameterIn{pParam, sliceParam, variadicParam}

		// results
		resultParam := in.NewParameterOut("res", sliceType, src)
		results := []*in.ParameterOut{resultParam}

		// preconditions
		preSlice := accessSlice(sliceParam, in.NewFullPerm(src))
		preVariadic := accessSlice(variadicParam, pParam)
		pPre := in.NewExprAssertion(in.NewLessCmp(in.NewNoPerm(src), pParam, src), src)
		pres := []in.Assertion{pPre, preSlice, preVariadic}

		// postconditions
		postLen := in.NewExprAssertion(
			in.NewEqCmp(
				in.NewLength(resultParam, src),
				in.NewAdd(in.NewLength(sliceParam, src), in.NewLength(variadicParam, src), src),
				src,
			),
			src,
		)
		postRes := accessSlice(resultParam, in.NewFullPerm(src))
		postVariadic := accessSlice(variadicParam, pParam)
		postCmpVariadicUnchanged := quantify(
			indexTrigger(variadicParam, sliceType),
			zeroToLen(variadicParam),
			func(i *in.BoundVar) in.Assertion {
				return ghostEq(
					in.NewIndexedExp(variadicParam, i, sliceType, src),
					in.NewOld(in.NewIndexedExp(variadicParam, i, sliceType, src), src),
				)
			},
		)
		postCmpSlice := quantify(
			indexTrigger(resultParam, sliceType),
			zeroToLen(sliceParam),
			func(i *in.BoundVar) in.Assertion {
				return ghostEq(
					in.NewIndexedExp(resultParam, i, sliceType, src),
					in.NewOld(in.NewIndexedExp(sliceParam, i, sliceType, src), src),
				)
			},
		)
		postCmpVariadicCopied := quantify(
			indexTrigger(resultParam, sliceType),
			func(i *in.BoundVar) in.Expr {
				return inRange(i, in.NewLength(sliceParam, src), in.NewLength(resultParam, src))
			},
			func(i *in.BoundVar) in.Assertion {
				return ghostEq(
					in.NewIndexedExp(resultParam, i, sliceType, src),
					in.NewIndexedExp(variadicParam, in.NewSub(i, in.NewLength(sliceParam, src), src), sliceType, src),
				)
			},
		)
		posts := []in.Assertion{postLen, postRes, postVariadic, postCmpVariadicUnchanged, postCmpSlice, postCmpVariadicCopied}

		measures := []in.TerminationMeasure{in.NewNonItfMethodWildcardMeasure(in.ExprOpt{}, src)}
		return in.NewFunction(x.Name, args, results, pres, posts, measures, nil, nil, src)

	case x.Tag == base.CopyFunctionTag && len(x.ArgsT) == 3:
		// requires 0 < p
		// requires forall i int :: { &dst[i] } (0 <= i && i < len(dst)) ==> acc(&dst[i], write)
		// requires forall i int :: { &src[i] } (0 <= i && i < len(src)) ==> acc(&src[i], p)
		// ensures len(dst) <= len(src) ==> res == len(dst)
		// ensures len(src) < len(dst) ==> res == len(src)
		// ensures forall i int :: { &dst[i] } 0 <= i && i < len(dst) ==> acc(&dst[i], write)
		// ensures forall i int :: { &src[i] } 0 <= i && i < len(src) ==> acc(&src[i], p)
		// ensures forall i int :: { &src[i] } 0 <= i && i < len(src) ==> src[i] === old(src[i])
		// ensures forall i int :: { &dst[i] } (0 <= i && i < len(src) && i < len(dst)) ==> dst[i] === old(src[i])
		// ensures forall i int :: { &dst[i] } (len(src) <= i && i < len(dst)) ==> dst[i] === old(dst[i])
		// func copy(dst, src []int, ghost p perm) (res int)

		// Upstream note: the case where `src` and `dst` are aliased is not supported. According to the
		// language spec, the result of copy should be independent of whether the memory referenced by the
		// arguments overlaps. This case used to be supported but was disabled in PR #439
		// (https://github.com/viperproject/gobra/pull/439/files) due to bad performance.
		t1, t2 := x.ArgsT[0], x.ArgsT[1]

		// parameters
		dstParam := in.NewParameterIn("dst", t1, src)
		dstUnderlyingType := underlyingSliceT(t1, ctx)
		srcParam := in.NewParameterIn("src", t2, src)
		srcUnderlyingType := underlyingSliceT(t2, ctx)
		pParam := in.NewParameterIn("p", in.NewPermissionT(theory.InParameter), src)
		args := []*in.ParameterIn{dstParam, srcParam, pParam}

		// results
		resParam := in.NewParameterOut("res", intT(theory.OutParameter), src)
		results := []*in.ParameterOut{resParam}

		// preconditions
		pPre := in.NewExprAssertion(in.NewLessCmp(in.NewNoPerm(src), pParam, src), src)
		preDst := quantify(
			indexTrigger(dstParam, dstUnderlyingType),
			zeroToLen(dstParam),
			indexAccess(dstParam, dstUnderlyingType, in.NewFullPerm(src)),
		)
		preSrc := quantify(
			indexTrigger(srcParam, srcUnderlyingType),
			zeroToLen(srcParam),
			indexAccess(srcParam, srcUnderlyingType, pParam),
		)

		pres := []in.Assertion{pPre, preDst, preSrc}

		// postconditions
		postRes1 := in.NewImplication(
			in.NewAtMostCmp(in.NewLength(dstParam, src), in.NewLength(srcParam, src), src),
			in.NewExprAssertion(in.NewEqCmp(in.NewLength(dstParam, src), resParam, src), src),
			src,
		)

		postRes2 := in.NewImplication(
			in.NewLessCmp(in.NewLength(srcParam, src), in.NewLength(dstParam, src), src),
			in.NewExprAssertion(in.NewEqCmp(in.NewLength(srcParam, src), resParam, src), src),
			src,
		)

		// the assertions in the pre-conditions can be reused here
		postDst := preDst
		postSrc := preSrc
		postSrcSame := quantify(
			indexTrigger(srcParam, srcUnderlyingType),
			zeroToLen(srcParam),
			func(i *in.BoundVar) in.Assertion {
				return ghostEq(
					in.NewIndexedExp(srcParam, i, srcUnderlyingType, src),
					in.NewOld(in.NewIndexedExp(srcParam, i, srcUnderlyingType, src), src),
				)
			},
		)
		postUpdate := quantify(
			indexTrigger(dstParam, dstUnderlyingType),
			func(i *in.BoundVar) in.Expr {
				return in.NewAnd(
					inRange(i, intLit(0, src), in.NewLength(srcParam, src)),
					inRange(i, intLit(0, src), in.NewLength(dstParam, src)),
					src,
				)
			},
			func(i *in.BoundVar) in.Assertion {
				return ghostEq(
					in.NewIndexedExp(dstParam, i, dstUnderlyingType, src),
					in.NewOld(in.NewIndexedExp(srcParam, i, srcUnderlyingType, src), src),
				)
			},
		)
		postDstSame := quantify(
			indexTrigger(dstParam, dstUnderlyingType),
			func(i *in.BoundVar) in.Expr {
				return inRange(i, in.NewLength(srcParam, src), in.NewLength(dstParam, src))
			},
			func(i *in.BoundVar) in.Assertion {
				return ghostEq(
					in.NewIndexedExp(dstParam, i, dstUnderlyingType, src),
					in.NewOld(in.NewIndexedExp(dstParam, i, dstUnderlyingType, src), src),
				)
			},
		)

		posts := []in.Assertion{postRes1, postRes2, postDst, postSrc, postSrcSame, postUpdate, postDstSame}

		measures := []in.TerminationMeasure{in.NewNonItfMethodWildcardMeasure(in.ExprOpt{}, src)}
		return in.NewFunction(x.Name, args, results, pres, posts, measures, nil, nil, src)
	}

	gobrautil.Violation("no function generation defined for tag " + x.Tag.Name() + " and arguments " + typeVectorString(x.ArgsT))
	return nil
}

// translateFPredicate omits the Scala ctx argument, which is @unused.
func (e *BuiltInEncoding) translateFPredicate(x *in.BuiltInFPredicate) *in.FPredicate {
	src := x.Info
	if x.Tag == base.PredTrueFPredTag {
		// pred PredTrue([args]) {
		//   true
		// }
		params := make([]*in.ParameterIn, len(x.ArgsT))
		for idx, arg := range x.ArgsT {
			rt.Assert(arg.GetAddressability() == theory.InParameter, nil)
			params[idx] = in.NewParameterIn("arg"+strconv.Itoa(idx), arg, src)
		}
		body := in.AssertionOpt{Value: in.NewExprAssertion(in.NewBoolLit(true, src), src), Defined: true}
		return in.NewFPredicate(x.Name, params, body, src)
	}

	gobrautil.Violation("no fpredicate generation defined for tag " + x.Tag.Name() + " and arguments " + typeVectorString(x.ArgsT))
	return nil
}

// translateMPredicate omits the Scala ctx argument, which is @unused.
func (e *BuiltInEncoding) translateMPredicate(x *in.BuiltInMPredicate) *in.MPredicate {
	src := x.Info
	rt.Assert(x.ReceiverT.GetAddressability() == theory.InParameter, nil)
	recvParam := in.NewParameterIn("c", x.ReceiverT, src)

	switch x.Tag {
	case base.IsChannelMPredTag:
		// pred (c chan T) IsChannel()
		return in.NewMPredicate(recvParam, x.Name, nil, in.AssertionOpt{}, src)
	case base.SendChannelMPredTag, base.RecvChannelMPredTag, base.ClosedMPredTag:
		// pred (c chan T) [tag.identifier]()
		return in.NewMPredicate(recvParam, x.Name, nil, in.AssertionOpt{}, src)
	case base.ClosureDebtMPredTag:
		// pred (c chan T) ClosureDebt(P pred(), dividend int, divisor int /* p perm */)
		predicateParam := in.NewParameterIn("P", in.NewPredT(nil, theory.InParameter), src)
		dividendParam := in.NewParameterIn("dividend", intT(theory.InParameter), src)
		divisorParam := in.NewParameterIn("divisor", intT(theory.InParameter), src)
		// val permissionAmountParam = in.Parameter.In("p", in.PermissionT(Addressability.inParameter))(src)
		args := []*in.ParameterIn{predicateParam, dividendParam, divisorParam /* permissionAmountParam */}
		return in.NewMPredicate(recvParam, x.Name, args, in.AssertionOpt{}, src)
	case base.TokenMPredTag:
		// pred (c chan T) Token(P pred())
		predicateParam := in.NewParameterIn("P", in.NewPredT(nil, theory.InParameter), src)
		return in.NewMPredicate(recvParam, x.Name, []*in.ParameterIn{predicateParam}, in.AssertionOpt{}, src)
	}

	gobrautil.Violation("no mpredicate generation defined for tag " + x.Tag.Name())
	return nil
}

// builtInMPredAccessible creates an accessible predicate for a built-in mpredicate.
func (e *BuiltInEncoding) builtInMPredAccessible(tag base.BuiltInMPredicateTag, recv in.Expr, args []in.Expr, src reporting.ParserInfo, ctx context.Context) *in.AccessiblePredicate {
	proxy := e.getOrGenerateMPredicate(tag, recv.GetTyp(), exprTypes(args), src, ctx)
	return in.NewAccessiblePredicate(in.NewMPredicateAccess(recv, proxy, args, src))
}

// builtInPureMethodCall creates a pure method call to a built-in method.
func (e *BuiltInEncoding) builtInPureMethodCall(tag base.BuiltInMethodTag, recv in.Expr, args []in.Expr, retType in.Type, src reporting.ParserInfo, ctx context.Context) *in.PureMethodCall {
	method := e.getOrGenerateMethod(tag, recv.GetTyp(), exprTypes(args), src, ctx)
	return in.NewPureMethodCall(recv, method, args, retType, false, src)
}

// exprTypes is Scala `args.map(_.typ)`.
func exprTypes(args []in.Expr) []in.Type {
	res := make([]in.Type, len(args))
	for i, a := range args {
		res[i] = a.GetTyp()
	}
	return res
}

// intT is Scala `in.IntT(addressability)` with the default kind.
func intT(addressability theory.Addressability) *in.IntT {
	return in.NewIntT(addressability, gobrautil.UnboundedInteger)
}

// intLit is Scala `in.IntLit(v)(src)` with the default kind and base.
func intLit(v int64, src reporting.ParserInfo) *in.IntLit {
	return in.NewIntLit(big.NewInt(v), gobrautil.UnboundedInteger, gobrautil.Decimal, src)
}

// underlyingSliceT returns the underlying slice type of t and reports a violation for any other type.
func underlyingSliceT(t in.Type, ctx context.Context) *in.SliceT {
	u := ctx.UnderlyingType(t)
	s, ok := u.(*in.SliceT)
	if !ok {
		gobrautil.Violation("Expected type with SliceT as underlying type, but got " + u.String() + " instead.")
	}
	return s
}

func isPermissionType(t in.Type) bool {
	_, ok := t.(*in.PermissionT)
	return ok
}

// typeVectorString is Scala's Vector.toString for a vector of types.
func typeVectorString(ts []in.Type) string {
	parts := make([]string, len(ts))
	for i, t := range ts {
		parts[i] = t.String()
	}
	return "Vector(" + strings.Join(parts, ", ") + ")"
}
