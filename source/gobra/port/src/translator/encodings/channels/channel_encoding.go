// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/channels/ChannelEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewChannelEncoding passes this
//     encoding as Self so that they see ChannelEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.Channel` pattern and the
//     translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.Channel(t) / m` is context.MatchChannel(ctx, e.GetTyp()) with
//     e.GetTyp().GetAddressability().
//   - The steps of a Scala for-comprehension run in order; `then` chains the steps without a result.
package channels

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// ChannelEncoding is the Scala class ChannelEncoding extends LeafTypeEncoding.
type ChannelEncoding struct {
	combinators.LeafTypeEncoding
    sourceMode bool // actual selected channel encoding owner
}

var _ combinators.LeafTypeEncoding = (*ChannelEncoding)(nil)

// NewChannelEncoding mirrors `new ChannelEncoding`.
func NewChannelEncoding() *ChannelEncoding{return newChannelEncoding(false)}
func NewScopedSourceChannelEncoding()*ChannelEncoding{return newChannelEncoding(true)}
func newChannelEncoding(sourceMode bool)*ChannelEncoding{
	e := &ChannelEncoding{sourceMode:sourceMode}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// channelContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func channelContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("channel encoding applied to an incomplete translator context")
	}
	return ctx
}

// channelMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func channelMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// freshName is Scala ctx.freshNames.next() on the (infinite) fresh-name iterator.
func freshName(ctx context.Context) string {
	name, ok := ctx.FreshNames().Next()
	if !ok {
		gobrautil.Violation("fresh name iterator exhausted")
	}
	return name
}

// then is Scala `_ <- w` followed by the rest of the for-comprehension.
func then[R any](w util.CodeWriter[util.Unit], next func() util.CodeWriter[R]) util.CodeWriter[R] {
	return util.FlatMap(w, func(util.Unit) util.CodeWriter[R] { return next() })
}

// Typ translates a type into a Viper type.
func (e *ChannelEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := channelContext(leafCtx)
	return util.NewPartialFunction(
		func(x in.Type) bool {
			x, _ = context.MatchAddressability(x)
			_, ok := context.MatchChannel(ctx, x)
			return ok
		},
		func(x in.Type) vpr.Type {
			x, m := context.MatchAddressability(x)
			if _, ok := context.MatchChannel(ctx, x); !ok {
				panic(rt.NewMatchError(x))
			}
			if m == theory.Exclusive {
				return vpr.Int // for now we simply map it to Viper Ints
			}
			return vpr.Ref
		},
	)
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// R[ dflt(channel[T]) ] -> 0
// R[ nil : channel[T] ] -> 0
// R[ <- (c: channel[T] ] ->
//
//	exhale acc([c].RecvChannel(), wildcard)
//	exhale [c].RecvGivenPerm()()
//	var res [ T ]
//	inhale [c].RecvChannel()
//	// if a non-zero value is received, this implies that the channel is not closed and thus the invariant holds:
//	// if a zero value is received, no knowledge about the channel's close state is gained
//	inhale res != Dflt[T] ==> [c].RecvGotPerm()(res)
//	res
func (e *ChannelEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := channelContext(leafCtx)
	zero := func(src in.Node) util.CodeWriter[vpr.Exp] {
		pos, info, errT := channelMeta(src)
		return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewIntLit(big.NewInt(0), pos, info, errT))
	}
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		{
			expr, typ := context.MatchTyped(x)
			if exp, ok := expr.(*in.DfltVal); ok {
				typ, mode := context.MatchAddressability(typ)
				if _, ok := context.MatchChannel(ctx, typ); ok && mode == theory.Exclusive {
					return zero(exp), true
				}
			}
		}
		{
			expr, typ := context.MatchTyped(x)
			if exp, ok := expr.(*in.NilLit); ok {
				if _, ok := context.MatchChannel(ctx, typ); ok {
					return zero(exp), true
				}
			}
		}
		if exp, ok := x.(*in.Receive); ok {
			channel, typ := context.MatchTyped(exp.Channel)
			typeParam, ok := context.MatchChannel(ctx, typ)
			if !ok {
				return util.CodeWriter[vpr.Exp]{}, false
			}
            if e.sourceMode{return scopedSourceReceive(exp,channel,typeParam,ctx),true}
			meta := in.Meta(exp)
			res := in.NewLocalVar(freshName(ctx), typeParam.WithAddressability(theory.Exclusive), exp.Info)
			vprRes := ctx.Variable(res)
			recvChannelPred := in.NewAccessiblePredicate(in.NewMPredicateAccess(channel, exp.RecvChannel, nil, exp.Info))

			// assert acc([c].RecvChannel(), wildcard)
			return then(assertSomePerm(recvChannelPred, exp, meta, receiveError(channel, ".RecvChannel()"), ctx), func() util.CodeWriter[vpr.Exp] {
				// exhale [c].RecvGivenPerm()()
				recvGivenPermInst := getChannelInvariantAccess(channel, exp.RecvGivenPerm, nil, nil, exp.Info)
				return then(exhaleAssertion(recvGivenPermInst, receiveError(channel, ".RecvGivenPerm()()"), ctx), func() util.CodeWriter[vpr.Exp] {
					// var res [ T ]
					return then(util.CodeLocal(vprRes), func() util.CodeWriter[vpr.Exp] {
						// inhale [c].RecvChannel()
						recvChannelFull := in.NewAccess(recvChannelPred, in.NewFullPerm(exp.Info), exp.Info)
						return then(inhaleAssertion(recvChannelFull, meta, ctx), func() util.CodeWriter[vpr.Exp] {
							// inhale res != Dflt[T] ==> [c].RecvGotPerm()(res)
							isNotZero := in.NewUneqCmp(res, in.NewDfltVal(res.GetTyp(), exp.Info), exp.Info)
							recvGotPermInst := getChannelInvariantAccess(channel, exp.RecvGotPerm, []in.Expr{res}, []in.Type{typeParam}, exp.Info)
							notZeroImpl := in.NewImplication(isNotZero, recvGotPermInst, exp.Info)
							return then(inhaleAssertion(notZeroImpl, meta, ctx), func() util.CodeWriter[vpr.Exp] {
								// res
								return ctx.Expression(res)
							})
						})
					})
				})
			}), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// scopedSourceReceive follows ChannelEncoding.scala57–92 at its original
// generator boundaries. The local pair/tuple projections represent
// compiler val-binding maps, never a public Scala tuple identity.
func scopedSourceReceive(exp *in.Receive,channel in.Expr,typeParam in.Type,ctx context.Context)util.CodeWriter[vpr.Exp]{
    meta:=in.Meta(exp)
    pos,info,errT:=meta.Position,meta.Info,meta.ErrorTrafo
    res:=in.NewLocalVar(freshName(ctx),typeParam.WithAddressability(theory.Exclusive),exp.Info)
    vprRes:=ctx.Variable(res)
    recvChannelPred:=in.NewAccessiblePredicate(in.NewMPredicateAccess(channel,exp.RecvChannel,nil,exp.Info))
    type unitAccess struct{u util.Unit; access *in.Access}
    type inhaleBinding struct{exp vpr.Exp; inhale *vpr.Inhale}
    type notZeroBinding struct{u util.Unit; isNotZero *in.UneqCmp; got *in.Access; implication *in.Implication}
    return util.FlatMap(ctx.Expression(in.NewCurrentPerm(recvChannelPred,exp.Info)),func(sendChannelPerm vpr.Exp)util.CodeWriter[vpr.Exp]{
        permission:=vpr.NewPermGtCmp(sendChannelPerm,vpr.NewNoPerm(pos,info,errT),pos,info,errT)
        asserted:=util.CodeAssertStmtInContext(ctx,permission,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
            return reporting.NewChannelReceiveError(info).DueTo(reporting.NewInsufficientPermissionFromTagError(channel.GetInfo().Tag()+".RecvChannel()"))
        })
        given:=util.Map(asserted,func(u util.Unit)unitAccess{
            return unitAccess{u,getChannelInvariantAccess(channel,exp.RecvGivenPerm,nil,nil,exp.Info)}
        })
        return util.FlatMap(given,func(g unitAccess)util.CodeWriter[vpr.Exp]{
            return util.FlatMap(ctx.Assertion(g.access),func(vprRecvGivenPermInst vpr.Exp)util.CodeWriter[vpr.Exp]{
                exhaled:=util.CodeExhaleInContext(ctx,vprRecvGivenPermInst,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
                    return reporting.NewChannelReceiveError(info).DueTo(reporting.NewInsufficientPermissionFromTagError(channel.GetInfo().Tag()+".RecvGivenPerm()()"))
                })
                return util.FlatMap(exhaled,func(util.Unit)util.CodeWriter[vpr.Exp]{
                    full:=util.Map(util.CodeLocal(vprRes),func(u util.Unit)unitAccess{
                        return unitAccess{u,in.NewAccess(recvChannelPred,in.NewFullPerm(exp.Info),exp.Info)}
                    })
                    return util.FlatMap(full,func(f unitAccess)util.CodeWriter[vpr.Exp]{
                        inhaled:=util.Map(ctx.Assertion(f.access),func(encoded vpr.Exp)inhaleBinding{
                            return inhaleBinding{encoded,vpr.NewInhale(encoded,pos,info,errT)}
                        })
                        return util.FlatMap(inhaled,func(i inhaleBinding)util.CodeWriter[vpr.Exp]{
                            notZero:=util.Map(util.CodeWrite(i.inhale),func(u util.Unit)notZeroBinding{
                                isNotZero:=in.NewUneqCmp(res,in.NewDfltVal(res.GetTyp(),exp.Info),exp.Info)
                                got:=getChannelInvariantAccess(channel,exp.RecvGotPerm,[]in.Expr{res},[]in.Type{typeParam},exp.Info)
                                implication:=in.NewImplication(isNotZero,got,exp.Info)
                                return notZeroBinding{u,isNotZero,got,implication}
                            })
                            return util.FlatMap(notZero,func(n notZeroBinding)util.CodeWriter[vpr.Exp]{
                                inhaled:=util.Map(ctx.Assertion(n.implication),func(encoded vpr.Exp)inhaleBinding{
                                    return inhaleBinding{encoded,vpr.NewInhale(encoded,pos,info,errT)}
                                })
                                return util.FlatMap(inhaled,func(i inhaleBinding)util.CodeWriter[vpr.Exp]{
                                    return util.FlatMap(util.CodeWrite(i.inhale),func(util.Unit)util.CodeWriter[vpr.Exp]{
                                        return util.Map(ctx.Expression(res),func(vprResRead vpr.Exp)vpr.Exp{return vprResRead})
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

// Statement encodes
//   - allocation of a new channel
//   - channel receive operation that returns received message as well as a success flag
//
// [r := make(chan T, bufferSize)] ->
//
//	assert 0 <= [bufferSize]
//	var a [ chan T ]
//	inhale [a].isChannel()
//	inhale [a].BufferSize() == [bufferSize]
//	r := a
//
// [(c : channel[T] <- (m : T)] ->
//
//	assert acc(SendChannel([c], wildcard)
//	exhale [c].SendGivenPerm()([m])
//	inhale [c].SendGotPerm()()
//
// Note: using an assertion instead of exhale & inhale (to model pre- and postcondition) allows us to
// assert a wildcard permission amount. Otherwise, a ghost perm argument would be required such that
// the same permission amount can be exhaled and inhaled.
//
// [resTarget, successTarget := <- (c : channel[T])] ->
//
//	exhale acc([c].RecvChannel(), wildcard)
//	exhale [c].RecvGivenPerm()()
//	var res [ T ]
//	var ok Bool
//	inhale [c].RecvChannel()
//	inhale ok ==> [c].RecvGotPerm()(res)
//	inhale not(ok) ==> [c].Closed() && res == Dflt[T]
//	resTarget := res
//	successTarget := ok
func (e *ChannelEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := channelContext(leafCtx)
	return rt.OrElse(func(x in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		switch stmt := x.(type) {
		case *in.MakeChannel:
			if stmt.TypeParam != nil {
                if e.sourceMode{return scopedSourceMakeChannel(stmt,ctx),true}
				return makeChannel(stmt, ctx), true
			}

		case *in.Send:
			// note that the message type might not be identical to the channel element type but is assignable (as checked by the type checker)!
			_, typ := context.MatchTyped(stmt.Channel)
			if typeParam, ok := context.MatchChannel(ctx, typ); ok {
                if e.sourceMode{return scopedSourceSend(stmt,typeParam,ctx),true}
				return send(stmt, typeParam, ctx), true
			}

		case *in.SafeReceive:
			_, typ := context.MatchTyped(stmt.Channel)
			if typeParam, ok := context.MatchChannel(ctx, typ); ok {
                if e.sourceMode{return scopedSourceSafeReceive(stmt,typeParam,ctx),true}
				return safeReceive(stmt, typeParam, ctx), true
			}
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}, e.LeafTypeEncoding.Statement(leafCtx))
}

// makeChannel is the case in.MakeChannel of Statement.
func makeChannel(stmt *in.MakeChannel, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	meta := in.Meta(stmt)
	pos, info, errT := meta.Position, meta.Info, meta.ErrorTrafo
	name := freshName(ctx)
	elemT := stmt.TypeParam.Elem.WithAddressability(theory.ChannelElement)
	a := in.NewLocalVar(name, in.NewChannelT(elemT, theory.Exclusive), stmt.Info)
	vprA := ctx.Variable(a)
	// create an unbuffered channel by default
	var bufferSizeArg in.Expr
	if stmt.BufferSizeArg.Defined {
		bufferSizeArg = stmt.BufferSizeArg.Value
	} else {
		bufferSizeArg = in.NewIntLit(big.NewInt(0), gobrautil.UnboundedInteger, gobrautil.Decimal, stmt.Info)
	}

	// var a [ chan T ]
	return util.CodeSeqn(then(util.CodeLocal(vprA), func() util.CodeWriter[vpr.Stmt] {
		return util.FlatMap(ctx.Expression(bufferSizeArg), func(vprBufferSize vpr.Exp) util.CodeWriter[vpr.Stmt] {
			// assert 0 <= [bufferSize]
			isBufferSizePositive := vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), pos, info, errT), vprBufferSize, pos, info, errT)
			preconditionError := func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
				return reporting.NewChannelMakePreconditionError(info)
			}
			return then(util.CodeAssertStmtInContext(ctx,isBufferSizePositive, preconditionError), func() util.CodeWriter[vpr.Stmt] {
				// inhale [a].isChannel()
				isChannelInst := in.NewAccess(
					in.NewAccessiblePredicate(in.NewMPredicateAccess(a, stmt.IsChannel, nil, stmt.Info)),
					in.NewFullPerm(stmt.Info),
					stmt.Info,
				)
				return then(inhaleAssertion(isChannelInst, meta, ctx), func() util.CodeWriter[vpr.Stmt] {
					// inhale [a].BufferSize() == [bufferSize]
					intT := in.NewIntT(theory.OutParameter, gobrautil.UnboundedInteger)
					bufferSizeCall := in.NewPureMethodCall(a, stmt.BufferSize, nil, intT, false, stmt.Info)
					bufferSizeEq := in.NewEqCmp(bufferSizeCall, bufferSizeArg, stmt.Info)
					return then(inhale(ctx.Expression(bufferSizeEq), meta), func() util.CodeWriter[vpr.Stmt] {
						// r := a
						return ctx.Assignment(in.NewAssigneeVar(stmt.Target), a, stmt)
					})
				})
			})
		})
	}))
}

// scopedSourceMakeChannel follows ChannelEncoding.scala132–167.
// Actual Option.getOrElse is lazy and the original comprehension
// retains each val-binding map and generator boundary. Its local
// tuple projections never require Scala tuple reference identity.
func scopedSourceMakeChannel(stmt *in.MakeChannel,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    meta:=in.Meta(stmt)
    pos,info,errT:=meta.Position,meta.Info,meta.ErrorTrafo
    name:=freshName(ctx)
    elemT:=stmt.TypeParam.Elem.WithAddressability(theory.ChannelElement)
    a:=in.NewLocalVar(name,in.NewChannelT(elemT,theory.Exclusive),stmt.Info)
    vprA:=ctx.Variable(a)
    var bufferSizeArg in.Expr
    if stmt.BufferSizeArg.Defined{
        bufferSizeArg=stmt.BufferSizeArg.Value
    }else{
        bufferSizeArg=in.NewIntLit(big.NewInt(0),gobrautil.UnboundedInteger,gobrautil.Decimal,stmt.Info)
    }
    type positiveBinding struct{exp vpr.Exp; positive *vpr.LeCmp}
    type unitAccess struct{u util.Unit; access *in.Access}
    type inhaleBinding struct{exp vpr.Exp; inhale *vpr.Inhale}
    type bufferBinding struct{u util.Unit; call *in.PureMethodCall; eq *in.EqCmp}
    return util.CodeSeqn(util.FlatMap(util.CodeLocal(vprA),func(util.Unit)util.CodeWriter[vpr.Stmt]{
        positive:=util.Map(ctx.Expression(bufferSizeArg),func(vprBufferSize vpr.Exp)positiveBinding{
            return positiveBinding{vprBufferSize,vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0),pos,info,errT),vprBufferSize,pos,info,errT)}
        })
        return util.FlatMap(positive,func(p positiveBinding)util.CodeWriter[vpr.Stmt]{
            asserted:=util.CodeAssertStmtInContext(ctx,p.positive,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
                return reporting.NewChannelMakePreconditionError(info)
            })
            isChannel:=util.Map(asserted,func(u util.Unit)unitAccess{
                access:=in.NewAccess(in.NewAccessiblePredicate(in.NewMPredicateAccess(a,stmt.IsChannel,nil,stmt.Info)),in.NewFullPerm(stmt.Info),stmt.Info)
                return unitAccess{u,access}
            })
            return util.FlatMap(isChannel,func(c unitAccess)util.CodeWriter[vpr.Stmt]{
                inhaled:=util.Map(ctx.Assertion(c.access),func(encoded vpr.Exp)inhaleBinding{
                    return inhaleBinding{encoded,vpr.NewInhale(encoded,pos,info,errT)}
                })
                return util.FlatMap(inhaled,func(i inhaleBinding)util.CodeWriter[vpr.Stmt]{
                    buffer:=util.Map(util.CodeWrite(i.inhale),func(u util.Unit)bufferBinding{
                        call:=in.NewPureMethodCall(a,stmt.BufferSize,nil,in.NewIntT(theory.OutParameter,gobrautil.UnboundedInteger),false,stmt.Info)
                        eq:=in.NewEqCmp(call,bufferSizeArg,stmt.Info)
                        return bufferBinding{u,call,eq}
                    })
                    return util.FlatMap(buffer,func(b bufferBinding)util.CodeWriter[vpr.Stmt]{
                        inhaled:=util.Map(ctx.Expression(b.eq),func(encoded vpr.Exp)inhaleBinding{
                            return inhaleBinding{encoded,vpr.NewInhale(encoded,pos,info,errT)}
                        })
                        return util.FlatMap(inhaled,func(i inhaleBinding)util.CodeWriter[vpr.Stmt]{
                            return util.FlatMap(util.CodeWrite(i.inhale),func(util.Unit)util.CodeWriter[vpr.Stmt]{
                                return util.Map(ctx.Assignment(in.NewAssigneeVar(stmt.Target),a,stmt),func(ass vpr.Stmt)vpr.Stmt{return ass})
                            })
                        })
                    })
                })
            })
        })
    }))
}

// send is the case in.Send of Statement.
func send(stmt *in.Send, typeParam in.Type, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	meta := in.Meta(stmt)
	pos, info, errT := meta.Position, meta.Info, meta.ErrorTrafo
	channel, message := stmt.Channel, stmt.Expr
	sendChannelPred := in.NewAccessiblePredicate(in.NewMPredicateAccess(channel, stmt.SendChannel, nil, stmt.Info))
	sendError := func(tag func() string) util.ReasonFn {
		return func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
			return reporting.NewChannelSendError(info).DueTo(reporting.NewInsufficientPermissionFromTagError(tag()))
		}
	}
	sendChannelError := sendError(func() string { return channel.GetInfo().Tag() + ".SendChannel()" })
	sendGivenPermError := sendError(func() string {
		return channel.GetInfo().Tag() + ".SendGivenPerm()(" + message.GetInfo().Tag() + ")"
	})

	// assert acc(SendChannel([c], wildcard)
	return util.CodeSeqn(then(assertSomePerm(sendChannelPred, stmt, meta, sendChannelError, ctx), func() util.CodeWriter[vpr.Stmt] {
		// exhale [c].SendGivenPerm()([m])
		sendGivenPermInst := getChannelInvariantAccess(channel, stmt.SendGivenPerm, []in.Expr{message}, []in.Type{typeParam}, stmt.Info)
		return then(exhaleAssertion(sendGivenPermInst, sendGivenPermError, ctx), func() util.CodeWriter[vpr.Stmt] {
			// inhale [c].SendGotPerm()()
			sendGotPermInst := getChannelInvariantAccess(channel, stmt.SendGotPerm, nil, nil, stmt.Info)
			return util.Map(ctx.Assertion(sendGotPermInst), func(vprSendGotPermInst vpr.Exp) vpr.Stmt {
				return vpr.NewInhale(vprSendGotPermInst, pos, info, errT)
			})
		})
	}))
}

// scopedSourceSend is the actual selected ChannelEncoding.scala170–193
// comprehension. Do not group expression+assert or assertion+exhale into
// separate helper Writers: that changes which DataContainer is combined
// at each original generator boundary. Local pair projections carry the
// source generator values through the val-binding map; no observable
// Scala tuple identity is asserted (these pairs never escape).
func scopedSourceSend(stmt *in.Send,typeParam in.Type,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    meta:=in.Meta(stmt)
    pos,info,errT:=meta.Position,meta.Info,meta.ErrorTrafo
    channel,message:=stmt.Channel,stmt.Expr
    sendChannelPred:=in.NewAccessiblePredicate(in.NewMPredicateAccess(channel,stmt.SendChannel,nil,stmt.Info))
    type unitAccess struct{u util.Unit; access *in.Access}
    type inhaleBinding struct{exp vpr.Exp; inhale *vpr.Inhale}
    return util.CodeSeqn(util.FlatMap(ctx.Expression(in.NewCurrentPerm(sendChannelPred,stmt.Info)),func(sendChannelPerm vpr.Exp)util.CodeWriter[vpr.Stmt]{
        permission:=vpr.NewPermGtCmp(sendChannelPerm,vpr.NewNoPerm(pos,info,errT),pos,info,errT)
        asserted:=util.CodeAssertStmtInContext(ctx,permission,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
            return reporting.NewChannelSendError(info).DueTo(reporting.NewInsufficientPermissionFromTagError(channel.GetInfo().Tag()+".SendChannel()"))
        })
        given:=util.Map(asserted,func(u util.Unit)unitAccess{
            return unitAccess{u,getChannelInvariantAccess(channel,stmt.SendGivenPerm,[]in.Expr{message},[]in.Type{typeParam},stmt.Info)}
        })
        return util.FlatMap(given,func(g unitAccess)util.CodeWriter[vpr.Stmt]{
            return util.FlatMap(ctx.Assertion(g.access),func(vprSendGivenPermInst vpr.Exp)util.CodeWriter[vpr.Stmt]{
                exhaled:=util.CodeExhaleInContext(ctx,vprSendGivenPermInst,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
                    return reporting.NewChannelSendError(info).DueTo(reporting.NewInsufficientPermissionFromTagError(channel.GetInfo().Tag()+".SendGivenPerm()("+message.GetInfo().Tag()+")"))
                })
                got:=util.Map(exhaled,func(u util.Unit)unitAccess{
                    return unitAccess{u,getChannelInvariantAccess(channel,stmt.SendGotPerm,nil,nil,stmt.Info)}
                })
                return util.FlatMap(got,func(g unitAccess)util.CodeWriter[vpr.Stmt]{
                    inhaled:=util.Map(ctx.Assertion(g.access),func(exp vpr.Exp)inhaleBinding{
                        return inhaleBinding{exp,vpr.NewInhale(exp,pos,info,errT)}
                    })
                    return util.Map(inhaled,func(b inhaleBinding)vpr.Stmt{return b.inhale})
                })
            })
        })
    }))
}

// safeReceive is the case in.SafeReceive of Statement.
func safeReceive(stmt *in.SafeReceive, typeParam in.Type, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	meta := in.Meta(stmt)
	channel := stmt.Channel
	res := in.NewLocalVar(freshName(ctx), typeParam.WithAddressability(theory.Exclusive), stmt.Info)
	vprRes := ctx.Variable(res)
	ok := in.NewLocalVar(freshName(ctx), in.NewBoolT(theory.Exclusive), stmt.Info)
	vprOk := ctx.Variable(ok)
	recvChannelPred := in.NewAccessiblePredicate(in.NewMPredicateAccess(channel, stmt.RecvChannel, nil, stmt.Info))

	// assert acc([c].RecvChannel(), wildcard)
	return util.CodeSeqn(then(assertSomePerm(recvChannelPred, stmt, meta, receiveError(channel, ".RecvChannel()"), ctx), func() util.CodeWriter[vpr.Stmt] {
		// exhale [c].RecvGivenPerm()()
		recvGivenPermInst := getChannelInvariantAccess(channel, stmt.RecvGivenPerm, nil, nil, stmt.Info)
		return then(exhaleAssertion(recvGivenPermInst, receiveError(channel, ".RecvGivenPerm()()"), ctx), func() util.CodeWriter[vpr.Stmt] {
			// var res [ T ]
			return then(util.CodeLocal(vprRes), func() util.CodeWriter[vpr.Stmt] {
				// var ok Bool
				return then(util.CodeLocal(vprOk), func() util.CodeWriter[vpr.Stmt] {
					// inhale [c].RecvChannel()
					recvChannelFull := in.NewAccess(recvChannelPred, in.NewFullPerm(stmt.Info), stmt.Info)
					return then(inhaleAssertion(recvChannelFull, meta, ctx), func() util.CodeWriter[vpr.Stmt] {
						// inhale ok ==> [c].RecvGotPerm()(res)
						recvGotPermInst := getChannelInvariantAccess(channel, stmt.RecvGotPerm, []in.Expr{res}, []in.Type{typeParam}, stmt.Info)
						okImpl := in.NewImplication(ok, recvGotPermInst, stmt.Info)
						return then(inhaleAssertion(okImpl, meta, ctx), func() util.CodeWriter[vpr.Stmt] {
							// inhale not(ok) ==> [c].Closed() && res == Dflt[T]
							closedPred := in.NewAccessiblePredicate(in.NewMPredicateAccess(channel, stmt.Closed, nil, stmt.Info))
							closedChannelInst := in.NewAccess(closedPred, in.NewFullPerm(stmt.Info), stmt.Info)
							isZero := in.NewExprAssertion(in.NewEqCmp(res, in.NewDfltVal(res.GetTyp(), stmt.Info), stmt.Info), stmt.Info)
							notOkImpl := in.NewImplication(
								in.NewNegation(ok, stmt.Info),
								in.NewSepAnd(closedChannelInst, isZero, stmt.Info),
								stmt.Info,
							)
							return then(inhaleAssertion(notOkImpl, meta, ctx), func() util.CodeWriter[vpr.Stmt] {
								// resTarget := res
								return util.FlatMap(ctx.Assignment(in.NewAssigneeVar(stmt.ResTarget), res, stmt), func(resAss vpr.Stmt) util.CodeWriter[vpr.Stmt] {
									return then(util.CodeWrite(resAss), func() util.CodeWriter[vpr.Stmt] {
										// successTarget := ok
										return ctx.Assignment(in.NewAssigneeVar(stmt.SuccessTarget), ok, stmt)
									})
								})
							})
						})
					})
				})
			})
		})
	}))
}

// scopedSourceSafeReceive follows the selected original source case,
// ChannelEncoding.scala195–254. Each generator retains its own Writer
// association, and each val-binding map its local value tuple projection.
func scopedSourceSafeReceive(stmt *in.SafeReceive,typeParam in.Type,ctx context.Context)util.CodeWriter[vpr.Stmt]{
    meta:=in.Meta(stmt)
    pos,info,errT:=meta.Position,meta.Info,meta.ErrorTrafo
    channel:=stmt.Channel
    res:=in.NewLocalVar(freshName(ctx),typeParam.WithAddressability(theory.Exclusive),stmt.Info)
    vprRes:=ctx.Variable(res)
    ok:=in.NewLocalVar(freshName(ctx),in.NewBoolT(theory.Exclusive),stmt.Info)
    vprOk:=ctx.Variable(ok)
    recvChannelPred:=in.NewAccessiblePredicate(in.NewMPredicateAccess(channel,stmt.RecvChannel,nil,stmt.Info))
    type unitAccess struct{u util.Unit; access *in.Access}
    type inhaleBinding struct{exp vpr.Exp; inhale *vpr.Inhale}
    type okBinding struct{u util.Unit; got *in.Access; implication *in.Implication}
    type closedBinding struct{u util.Unit; pred *in.AccessiblePredicate; closed *in.Access; zero *in.ExprAssertion; implication *in.Implication}
    return util.CodeSeqn(util.FlatMap(ctx.Expression(in.NewCurrentPerm(recvChannelPred,stmt.Info)),func(sendChannelPerm vpr.Exp)util.CodeWriter[vpr.Stmt]{
        permission:=vpr.NewPermGtCmp(sendChannelPerm,vpr.NewNoPerm(pos,info,errT),pos,info,errT)
        asserted:=util.CodeAssertStmtInContext(ctx,permission,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
            return reporting.NewChannelReceiveError(info).DueTo(reporting.NewInsufficientPermissionFromTagError(channel.GetInfo().Tag()+".RecvChannel()"))
        })
        given:=util.Map(asserted,func(u util.Unit)unitAccess{
            return unitAccess{u,getChannelInvariantAccess(channel,stmt.RecvGivenPerm,nil,nil,stmt.Info)}
        })
        return util.FlatMap(given,func(g unitAccess)util.CodeWriter[vpr.Stmt]{
            return util.FlatMap(ctx.Assertion(g.access),func(vprRecvGivenPermInst vpr.Exp)util.CodeWriter[vpr.Stmt]{
                exhaled:=util.CodeExhaleInContext(ctx,vprRecvGivenPermInst,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
                    return reporting.NewChannelReceiveError(info).DueTo(reporting.NewInsufficientPermissionFromTagError(channel.GetInfo().Tag()+".RecvGivenPerm()()"))
                })
                return util.FlatMap(exhaled,func(util.Unit)util.CodeWriter[vpr.Stmt]{
                    return util.FlatMap(util.CodeLocal(vprRes),func(util.Unit)util.CodeWriter[vpr.Stmt]{
                        full:=util.Map(util.CodeLocal(vprOk),func(u util.Unit)unitAccess{
                            return unitAccess{u,in.NewAccess(recvChannelPred,in.NewFullPerm(stmt.Info),stmt.Info)}
                        })
                        return util.FlatMap(full,func(f unitAccess)util.CodeWriter[vpr.Stmt]{
                            inhaled:=util.Map(ctx.Assertion(f.access),func(encoded vpr.Exp)inhaleBinding{
                                return inhaleBinding{encoded,vpr.NewInhale(encoded,pos,info,errT)}
                            })
                            return util.FlatMap(inhaled,func(i inhaleBinding)util.CodeWriter[vpr.Stmt]{
                                okImpl:=util.Map(util.CodeWrite(i.inhale),func(u util.Unit)okBinding{
                                    got:=getChannelInvariantAccess(channel,stmt.RecvGotPerm,[]in.Expr{res},[]in.Type{typeParam},stmt.Info)
                                    implication:=in.NewImplication(ok,got,stmt.Info)
                                    return okBinding{u,got,implication}
                                })
                                return util.FlatMap(okImpl,func(o okBinding)util.CodeWriter[vpr.Stmt]{
                                    inhaled:=util.Map(ctx.Assertion(o.implication),func(encoded vpr.Exp)inhaleBinding{
                                        return inhaleBinding{encoded,vpr.NewInhale(encoded,pos,info,errT)}
                                    })
                                    return util.FlatMap(inhaled,func(i inhaleBinding)util.CodeWriter[vpr.Stmt]{
                                        notOk:=util.Map(util.CodeWrite(i.inhale),func(u util.Unit)closedBinding{
                                            closedPred:=in.NewAccessiblePredicate(in.NewMPredicateAccess(channel,stmt.Closed,nil,stmt.Info))
                                            closed:=in.NewAccess(closedPred,in.NewFullPerm(stmt.Info),stmt.Info)
                                            zero:=in.NewExprAssertion(in.NewEqCmp(res,in.NewDfltVal(res.GetTyp(),stmt.Info),stmt.Info),stmt.Info)
                                            implication:=in.NewImplication(in.NewNegation(ok,stmt.Info),in.NewSepAnd(closed,zero,stmt.Info),stmt.Info)
                                            return closedBinding{u,closedPred,closed,zero,implication}
                                        })
                                        return util.FlatMap(notOk,func(n closedBinding)util.CodeWriter[vpr.Stmt]{
                                            inhaled:=util.Map(ctx.Assertion(n.implication),func(encoded vpr.Exp)inhaleBinding{
                                                return inhaleBinding{encoded,vpr.NewInhale(encoded,pos,info,errT)}
                                            })
                                            return util.FlatMap(inhaled,func(i inhaleBinding)util.CodeWriter[vpr.Stmt]{
                                                return util.FlatMap(util.CodeWrite(i.inhale),func(util.Unit)util.CodeWriter[vpr.Stmt]{
                                                    return util.FlatMap(ctx.Assignment(in.NewAssigneeVar(stmt.ResTarget),res,stmt),func(resAss vpr.Stmt)util.CodeWriter[vpr.Stmt]{
                                                        return util.FlatMap(util.CodeWrite(resAss),func(util.Unit)util.CodeWriter[vpr.Stmt]{
                                                            return util.Map(ctx.Assignment(in.NewAssigneeVar(stmt.SuccessTarget),ok,stmt),func(okAss vpr.Stmt)vpr.Stmt{return okAss})
                                                        })
                                                    })
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })
    }))
}

// receiveError is `(info, _) => ChannelReceiveError(info) dueTo
// InsufficientPermissionFromTagError(s"${channel.info.tag}<suffix>")`.
func receiveError(channel in.Expr, suffix string) util.ReasonFn {
	return func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
		return reporting.NewChannelReceiveError(info).DueTo(reporting.NewInsufficientPermissionFromTagError(channel.GetInfo().Tag() + suffix))
	}
}

// assertSomePerm asserts that some permission to pred is held, i.e. `assert acc(pred, wildcard)`.
func assertSomePerm(pred *in.AccessiblePredicate, src in.Node, meta reporting.VprMeta, reasonT util.ReasonFn, ctx context.Context) util.CodeWriter[util.Unit] {
	pos, info, errT := meta.Position, meta.Info, meta.ErrorTrafo
	return util.FlatMap(ctx.Expression(in.NewCurrentPerm(pred, src.GetInfo())), func(perm vpr.Exp) util.CodeWriter[util.Unit] {
		return util.CodeAssertStmtInContext(ctx,vpr.NewPermGtCmp(perm, vpr.NewNoPerm(pos, info, errT), pos, info, errT), reasonT)
	})
}

// exhaleAssertion translates ass and exhales it.
func exhaleAssertion(ass in.Assertion, reasonT util.ReasonFn, ctx context.Context) util.CodeWriter[util.Unit] {
	return util.FlatMap(ctx.Assertion(ass), func(vprAss vpr.Exp) util.CodeWriter[util.Unit] {
		return util.CodeExhaleInContext(ctx,vprAss, reasonT)
	})
}

// inhaleAssertion translates ass and inhales it with the captured source information.
func inhaleAssertion(ass in.Assertion, meta reporting.VprMeta, ctx context.Context) util.CodeWriter[util.Unit] {
	return inhale(ctx.Assertion(ass), meta)
}

// inhale writes an inhale of the translated expression with the captured source information.
func inhale(w util.CodeWriter[vpr.Exp], meta reporting.VprMeta) util.CodeWriter[util.Unit] {
	pos, info, errT := meta.Position, meta.Info, meta.ErrorTrafo
	return util.FlatMap(w, func(exp vpr.Exp) util.CodeWriter[util.Unit] {
		return util.CodeWrite(vpr.NewInhale(exp, pos, info, errT))
	})
}

// getChannelInvariantAccess constructs `[channel].invariant()([args])`.
func getChannelInvariantAccess(channel in.Expr, invariant *in.MethodProxy, args []in.Expr, argTypes []in.Type, src reporting.ParserInfo) *in.Access {
	rt.Require(len(args) == len(argTypes), nil)
	permReturnT := in.NewPredT(argTypes, theory.OutParameter)
	permPred := in.NewPureMethodCall(channel, invariant, nil, permReturnT, false, src)
	return in.NewAccess(in.NewAccessiblePredExpr(in.NewPredExprInstance(permPred, args, src)), in.NewFullPerm(src), src)
}
