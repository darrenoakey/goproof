// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/defaults/DefaultPredicateEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.

package defaults

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/context"
    baseutil "gobra-direct/util"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// DefaultPredicateEncoding mirrors class DefaultPredicateEncoding extends Encoding.
type DefaultPredicateEncoding struct {
	combinators.Encoding
    sourceMode bool
}

var _ combinators.Encoding = (*DefaultPredicateEncoding)(nil)

func NewDefaultPredicateEncoding() *DefaultPredicateEncoding {return newDefaultPredicateEncoding(false)}
func NewScopedSourceDefaultPredicateEncoding() *DefaultPredicateEncoding {return newDefaultPredicateEncoding(true)}
func newDefaultPredicateEncoding(sourceMode bool) *DefaultPredicateEncoding {
	e := &DefaultPredicateEncoding{sourceMode:sourceMode}
	e.Encoding = newEncodingBase(e)
	return e
}

func (e *DefaultPredicateEncoding) Predicate(ctx combinators.Context) rt.PF[in.Member, util.MemberWriter[*vpr.Predicate]] {
	return func(m in.Member) (util.MemberWriter[*vpr.Predicate], bool) {
		switch x := m.(type) {
		case *in.MPredicate:
			return e.MPredicateDefault(x, ctx), true
		case *in.FPredicate:
			return e.FPredicateDefault(x, ctx), true
		}
		return util.MemberWriter[*vpr.Predicate]{}, false
	}
}

func (e *DefaultPredicateEncoding) MPredicateDefault(pred *in.MPredicate, encCtx combinators.Context) util.MemberWriter[*vpr.Predicate] {
    if e.sourceMode&&pred.ScopedSourcePredicateMemberMarked(){
        f,known:=pred.ScopedSourcePredicateMemberFields();if !known{panic(sourcePureEncodingUnavailable{})}
        return sourceEncodePredicate(pred,func()string{return pred.Name.UniqueName},func()*in.ParameterIn{return pred.Receiver},f,encCtx)
    }
	ctx := fullContext(encCtx)
	pos, info, errT := metaOf(pred)

	vRecv := ctx.Variable(pred.Receiver)
	vRecvPres := util.SequenceWriters(varPreconditions([]*in.ParameterIn{pred.Receiver}, ctx))
	vArgs := variables(pred.Args, ctx)
	vArgPres := util.SequenceWriters(varPreconditions(pred.Args, ctx))

	body := util.UnitWriter[util.MemberKind](rt.None[vpr.Exp]())
	if pred.Body.Defined {
		body = util.FlatMap(vRecvPres, func(rwc []vpr.Exp) util.MemberWriter[rt.Option[vpr.Exp]] {
			return util.FlatMap(vArgPres, func(awc []vpr.Exp) util.MemberWriter[rt.Option[vpr.Exp]] {
				return util.Map(ctx.Postcondition(pred.Body.Value), func(vBody vpr.Exp) rt.Option[vpr.Exp] {
					return rt.Some(util.BigAnd(append(append(append([]vpr.Exp{}, rwc...), awc...), vBody), pos, info, errT))
				})
			})
		})
	}
	return util.Map(body, func(vBody rt.Option[vpr.Exp]) *vpr.Predicate {
		return vpr.NewPredicate(pred.Name.UniqueName, append([]*vpr.LocalVarDecl{vRecv}, vArgs...), vBody, pos, info, errT)
	})
}

func (e *DefaultPredicateEncoding) FPredicateDefault(pred *in.FPredicate, encCtx combinators.Context) util.MemberWriter[*vpr.Predicate] {
    if e.sourceMode&&pred.ScopedSourcePredicateMemberMarked(){
        f,known:=pred.ScopedSourcePredicateMemberFields();if !known{panic(sourcePureEncodingUnavailable{})}
        return sourceEncodePredicate(pred,func()string{return pred.Name.Name},nil,f,encCtx)
    }
	ctx := fullContext(encCtx)
	pos, info, errT := metaOf(pred)

	vArgs := variables(pred.Args, ctx)
	vArgPres := util.SequenceWriters(varPreconditions(pred.Args, ctx))

	body := util.UnitWriter[util.MemberKind](rt.None[vpr.Exp]())
	if pred.Body.Defined {
		body = util.FlatMap(vArgPres, func(wc []vpr.Exp) util.MemberWriter[rt.Option[vpr.Exp]] {
			return util.Map(ctx.Postcondition(pred.Body.Value), func(vBody vpr.Exp) rt.Option[vpr.Exp] {
				return rt.Some(util.BigAnd(append(append([]vpr.Exp{}, wc...), vBody), pos, info, errT))
			})
		})
	}
	return util.Map(body, func(vBody rt.Option[vpr.Exp]) *vpr.Predicate {
		return vpr.NewPredicate(pred.Name.Name, vArgs, vBody, pos, info, errT)
	})
}

// Assertion encodes assertions.
//
// Constraints:
//   - in.Access with in.PredicateAccess has to encode to vpr.PredicateAccessPredicate.
//
//	[acc(  p(as), perm] -> p(Argument[as], Permission[perm])
//	[acc(e.p(as), perm] -> p(Argument[e], Argument[as], Permission[perm])
func (e *DefaultPredicateEncoding) Assertion(encCtx combinators.Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	ctx := fullContext(encCtx)
	return func(a in.Assertion) (util.CodeWriter[vpr.Exp], bool) {
		acc, ok := a.(*in.Access)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		accessible, ok := acc.E.(*in.AccessiblePredicate)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		switch op := accessible.Op.(type) {
		case *in.FPredicateAccess:
            if e.sourceMode{return scopedSourceDefaultFPredicateAccess(acc,op,ctx),true}
			pos, info, errT := metaOf(acc)
			return util.FlatMap(util.SequenceWriters(mapSlice(op.Args, ctx.Expression)), func(vArgs []vpr.Exp) util.CodeWriter[vpr.Exp] {
				pacc := vpr.NewPredicateAccess(vArgs, op.Pred.Name, pos, info, errT)
				return util.Map(ctx.Expression(acc.P), func(vPerm vpr.Exp) vpr.Exp {
					return vpr.NewPredicateAccessPredicate(pacc, rt.Some(vPerm), pos, info, errT)
				})
			}), true
		case *in.MPredicateAccess:
            if e.sourceMode{return scopedSourceDefaultMPredicateAccess(acc,op,ctx),true}
			pos, info, errT := metaOf(acc)
			return util.FlatMap(ctx.Expression(op.Recv), func(vRecv vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.FlatMap(util.SequenceWriters(mapSlice(op.Args, ctx.Expression)), func(vArgs []vpr.Exp) util.CodeWriter[vpr.Exp] {
					pacc := vpr.NewPredicateAccess(append([]vpr.Exp{vRecv}, vArgs...), op.Pred.UniqueName, pos, info, errT)
					return util.Map(ctx.Expression(acc.P), func(vPerm vpr.Exp) vpr.Exp {
						return vpr.NewPredicateAccessPredicate(pacc, rt.Some(vPerm), pos, info, errT)
					})
				})
			}), true
		default:
			return util.CodeWriter[vpr.Exp]{}, false
		}
	}
}

func (*DefaultPredicateEncoding) Statement(encCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := fullContext(encCtx)
	return func(s in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		switch s := s.(type) {
		case *in.Fold:
			pos, info, errT := metaOf(s)
			return util.Map(ctx.Assertion(s.Acc), func(a vpr.Exp) vpr.Stmt {
				return vpr.NewFold(rt.As[*vpr.PredicateAccessPredicate](a), pos, info, errT)
			}), true
		case *in.Unfold:
			pos, info, errT := metaOf(s)
			return util.Map(ctx.Assertion(s.Acc), func(a vpr.Exp) vpr.Stmt {
				return vpr.NewUnfold(rt.As[*vpr.PredicateAccessPredicate](a), pos, info, errT)
			}), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}
}

func (*DefaultPredicateEncoding) Expression(encCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := fullContext(encCtx)
	return func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		unfold, ok := x.(*in.Unfolding)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		pos, info, errT := metaOf(unfold)
		return util.FlatMap(ctx.Assertion(unfold.Acc), func(a vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.Map(util.CodePure(ctx.Expression(unfold.In)), func(e vpr.Exp) vpr.Exp {
				return vpr.NewUnfolding(rt.As[*vpr.PredicateAccessPredicate](a), e, pos, info, errT)
			})
		}), true
	}
}

// Pinned DefaultPredicateEncoding.scala92–109 actual val pacc is a
// separate writer map; capture extracted perm before vprMeta. Read typed op fields at their original use. The
// selected source arguments are precisely cl.sequence of original
// Vector, or original receiver +: Vector, never a native Args field.
type scopedSourceDefaultPredicateBinding struct{args []vpr.Exp; loc *vpr.PredicateAccess}

func scopedSourceDefaultFPredicateAccess(acc *in.Access,op *in.FPredicateAccess,ctx context.Context)util.CodeWriter[vpr.Exp]{
    perm:=acc.P
    pos,info,errT:=metaOf(acc)
    if op.ScopedSourcePredicateArgsMarked(){
        args,known:=op.ScopedSourcePredicateArgs()
        if !known{panic(sourcePredicateEncodingUnavailable{})}
        bound:=util.Map(sourcePredicateExpressions(args,ctx),func(values in.SourceDesugarResultVector[vpr.Exp])sourcePredicateLowerBinding{
            vector,known:=vpr.ScopedSourceFuncAppFromWriterVector(values.SourceEffects())
            if !known{panic(sourcePredicateEncodingUnavailable{})}
            loc,known:=vpr.ScopedSourceNewPredicateAccessVector(vector,op.Pred.Name,pos,info,errT)
            if !known{panic(sourcePredicateEncodingUnavailable{})}
            return sourcePredicateLowerBinding{values,loc}
        })
        return util.FlatMap(bound,func(binding sourcePredicateLowerBinding)util.CodeWriter[vpr.Exp]{
            return util.Map(ctx.Expression(perm),func(vPerm vpr.Exp)vpr.Exp{
                result,known:=vpr.ScopedSourceNewPredicateAccessPredicateSome(binding.loc,vPerm,pos,info,errT)
                if !known{panic(sourcePredicateEncodingUnavailable{})}
                return result
            })
        })
    }
    bound:=util.Map(util.SequenceWriters(mapSlice(op.Args,ctx.Expression)),func(values []vpr.Exp)scopedSourceDefaultPredicateBinding{
        name:=op.Pred.Name
        if vector,known:=vpr.ScopedSourceFuncAppWriterVector(values);known{
            if loc,known:=vpr.ScopedSourceNewPredicateAccessVector(vector,name,pos,info,errT);known{
                return scopedSourceDefaultPredicateBinding{values,loc}
            }
        }
        return scopedSourceDefaultPredicateBinding{values,vpr.NewPredicateAccess(values,name,pos,info,errT)}
    })
    return util.FlatMap(bound,func(binding scopedSourceDefaultPredicateBinding)util.CodeWriter[vpr.Exp]{
        return util.Map(ctx.Expression(perm),func(vPerm vpr.Exp)vpr.Exp{
            return vpr.NewPredicateAccessPredicate(binding.loc,rt.Some(vPerm),pos,info,errT)
        })
    })
}
func scopedSourceDefaultMPredicateAccess(acc *in.Access,op *in.MPredicateAccess,ctx context.Context)util.CodeWriter[vpr.Exp]{
    perm:=acc.P
    pos,info,errT:=metaOf(acc)
    return util.FlatMap(ctx.Expression(op.Recv),func(vRecv vpr.Exp)util.CodeWriter[vpr.Exp]{
        if op.ScopedSourcePredicateArgsMarked(){
            args,known:=op.ScopedSourcePredicateArgs()
            if !known{panic(sourcePredicateEncodingUnavailable{})}
            bound:=util.Map(sourcePredicateExpressions(args,ctx),func(values in.SourceDesugarResultVector[vpr.Exp])sourcePredicateLowerBinding{
                vector,known:=vpr.ScopedSourceFuncAppFromWriterVector(values.SourceEffects())
                if !known{panic(sourcePredicateEncodingUnavailable{})}
                prefixed,known:=vector.Prepend(vRecv)
                if !known{panic(sourcePredicateEncodingUnavailable{})}
                loc,known:=vpr.ScopedSourceNewPredicateAccessVector(prefixed,op.Pred.UniqueName,pos,info,errT)
                if !known{panic(sourcePredicateEncodingUnavailable{})}
                return sourcePredicateLowerBinding{values,loc}
            })
            return util.FlatMap(bound,func(binding sourcePredicateLowerBinding)util.CodeWriter[vpr.Exp]{
                return util.Map(ctx.Expression(perm),func(vPerm vpr.Exp)vpr.Exp{
                    result,known:=vpr.ScopedSourceNewPredicateAccessPredicateSome(binding.loc,vPerm,pos,info,errT)
                    if !known{panic(sourcePredicateEncodingUnavailable{})}
                    return result
                })
            })
        }
        bound:=util.Map(util.SequenceWriters(mapSlice(op.Args,ctx.Expression)),func(values []vpr.Exp)scopedSourceDefaultPredicateBinding{
            if vector,known:=vpr.ScopedSourceFuncAppWriterVector(values);known{
                if prefixed,known:=vector.Prepend(vRecv);known{
                    name:=op.Pred.UniqueName
                    if loc,known:=vpr.ScopedSourceNewPredicateAccessVector(prefixed,name,pos,info,errT);known{
                        return scopedSourceDefaultPredicateBinding{values,loc}
                    }
                    baseutil.Violation("known predicate source Vector constructor")
                }
            }
            prefixed:=rt.Prepend(vRecv,values)
            return scopedSourceDefaultPredicateBinding{values,vpr.NewPredicateAccess(prefixed,op.Pred.UniqueName,pos,info,errT)}
        })
        return util.FlatMap(bound,func(binding scopedSourceDefaultPredicateBinding)util.CodeWriter[vpr.Exp]{
            return util.Map(ctx.Expression(perm),func(vPerm vpr.Exp)vpr.Exp{
                return vpr.NewPredicateAccessPredicate(binding.loc,rt.Some(vPerm),pos,info,errT)
            })
        })
    })
}
