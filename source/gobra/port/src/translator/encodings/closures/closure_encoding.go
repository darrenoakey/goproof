// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/closures/ClosureEncoding.scala.
//
// Translation notes:
//   - vpr is the flat Go package of the Viper port, gobra-direct/viper/silver (AST, verifier errors and
//     reasons, termination plugin).
//   - `extends LeafTypeEncoding` embeds the interface, backed by a LeafTypeEncodingImpl whose Self is this
//     encoding, so that the trait bodies see the overridden Typ. The overrides take combinators.Context,
//     as the TypeEncoding interface demands; fullContext recovers the complete translator context.
//   - Scala `default(super.f(ctx)) { cases }` is `f orElse dflt` (TypeEncoding.scala:473), i.e.
//     rt.OrElse(cases, super): the new cases are tried first and the super encoding is the fallback.
//     As in Scala, `super.f(ctx)` is evaluated eagerly as an argument.
//   - for-comprehensions over writers become util.FlatMap/util.Map chains in the same order.
//   - `proofIterator.name` forces the lazy val, which is what makes finalize emit the iterator.
package closures

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
	vpr "gobra-direct/viper/silver"
)

// ClosureEncoding is the Go port of `class ClosureEncoding extends LeafTypeEncoding`.
type ClosureEncoding struct {
	combinators.LeafTypeEncoding
    sourceMode bool // actual selected ClosureEncoding diagnostic owner

	Specs  *ClosureSpecsEncoder
	Domain *ClosureDomainEncoder
	Moe    *MethodObjectEncoder

	needProofIterator bool
	proofIteratorMemo *vpr.Method
}

var _ combinators.LeafTypeEncoding = (*ClosureEncoding)(nil)

// NewClosureEncoding constructs the encoding and wires the Scala `val`s:
//
//	val specs = new ClosureSpecsEncoder
//	val domain = new ClosureDomainEncoder(specs)
//	val moe = new MethodObjectEncoder(domain)
func NewClosureEncoding() *ClosureEncoding{return newClosureEncoding(false)}
func NewScopedSourceClosureEncoding()*ClosureEncoding{return newClosureEncoding(true)}
func newClosureEncoding(sourceMode bool)*ClosureEncoding{
	e := &ClosureEncoding{sourceMode:sourceMode}
	e.Specs = newClosureSpecsEncoder(sourceMode)
	e.Domain = NewClosureDomainEncoder(e.Specs)
	e.Moe = newMethodObjectEncoder(e.Domain,sourceMode)
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// Typ translates a type into a Viper type.
//
// [T°] -> Closure (the Closure domain)
// [T@] -> Ref
func (e *ClosureEncoding) Typ(combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	// case in.FunctionT(_, _, addr): the type itself, not its underlying type
	isDefinedAt := func(t in.Type) bool {
		_, ok := t.(*in.FunctionT)
		return ok
	}
	apply := func(t in.Type) vpr.Type {
		f, ok := t.(*in.FunctionT)
		if !ok {
			panic(rt.NewMatchError(t))
		}
		if f.Addressability == theory.Exclusive {
			return e.Domain.VprType()
		}
		return vpr.Ref
	}
	return util.NewPartialFunction(isDefinedAt, apply)
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// R[ pure? func funcLitName(_)_ { _ } ] -> closureGet$funcLitName([ pointers to captured vars ])
// R[ funcName ] -> closureGet$funcName()
// R[ recv.methName ] -> closureGet$[methName]([recv])
// R[ funcLitName ] -> closure (only appears inside the body of funcLitName)
// R[ cl(args) as spec{params} ] -> closureCall$[spec]$[idx of params]([cl], [vars captured by cl], [args + params])
// R[ cl implements spec{params} ] -> closureImplements$[spec]$[idx of params]([cl], [params])
// R[ nil: func(_)_ ] -> closureNil()
// R[ dflt(func(_)_) ] -> closureNil()
func (e *ClosureEncoding) Expression(c combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := fullContext(c)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case in.FunctionLitLike:
			return e.Specs.CallToClosureGetter(n.GetName(), n.GetCaptured(), ctx), true

		case *in.FunctionObject:
			return e.Specs.CallToClosureGetter(n.Func, nil, ctx), true

		case *in.MethodObject:
			return e.Moe.encodeMethodObject(n, ctx), true

		case *in.ClosureObject:
			// A closure object is guaranteed to only be present directly within the closure with the same name
			pos, info, errT := metaOf(n)
			return util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewLocalVar(names.ClosureArg, e.Domain.VprType(), pos, info, errT))), true

		case *in.PureClosureCall:
			return e.Specs.pureClosureCall(n, ctx), true

		case *in.ClosureImplements:
			return e.Specs.closureImplementsExpression(n, ctx), true

		case *in.DfltVal:
			// case e@in.DfltVal(_) :: ctx.Function(t) / Exclusive => nilClosure(e, t)(ctx)
			if t, ok := context.MatchFunction(ctx, n.Typ); ok && n.Typ.GetAddressability() == theory.Exclusive {
				return e.nilClosure(n, t, ctx), true
			}
			return util.CodeWriter[vpr.Exp]{}, false

		case *in.NilLit:
			// case e@in.NilLit(_) :: ctx.Function(t) => nilClosure(e, t)(ctx)
			if t, ok := context.MatchFunction(ctx, n.Typ); ok {
				return e.nilClosure(n, t, ctx), true
			}
			return util.CodeWriter[vpr.Exp]{}, false
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(c))
}

// nilClosure is Scala `in.DomainFunctionCall(in.DomainFuncProxy(Names.closureNilFunc, Names.closureDomain)(e.info), Vector.empty, fTyp)(e.info)`,
// translated through the context.
func (e *ClosureEncoding) nilClosure(expr in.Expr, fTyp *in.FunctionT, ctx context.Context) util.CodeWriter[vpr.Exp] {
	return ctx.Expression(in.NewDomainFunctionCall(
		in.NewDomainFuncProxy(names.ClosureNilFunc, names.ClosureDomain, expr.GetInfo()),
		nil,
		fTyp,
		expr.GetInfo(),
	))
}

// Statement encodes:
//
// [ts := cl(args) as spec{params}] -> [ts] := closureCall$[spec]$[idx of params]([cl], [vars captured by cl], [args + params])
// [proof cl implements spec { BODY }] -> see specImplementationProof
func (e *ClosureEncoding) Statement(c combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := fullContext(c)
	return rt.OrElse(func(x in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		switch n := x.(type) {
		case *in.ClosureCall:
			return e.Specs.closureCall(n, ctx), true

		case *in.GoClosureCall:
			return e.Specs.goClosureCall(n, ctx), true

		case *in.SpecImplementationProof:
			return e.specImplementationProof(n, ctx), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}, e.LeafTypeEncoding.Statement(c))
}

// Finalize is Scala `override def finalize(addMemberFn)`.
func (e *ClosureEncoding) Finalize(addMemberFn func(vpr.Member)) {
	e.Domain.Finalize(addMemberFn)
	e.Specs.Finalize(addMemberFn)
	e.Moe.Finalize(addMemberFn)
	if e.needProofIterator {
		addMemberFn(e.proofIterator())
	}
}

// proofIterator encodes (Scala `private lazy val proofIterator`, which sets needProofIterator = true):
//
//	method closureProofIterator() returns (res: Int)
//	  requires decreases
//
// This is used in specImplementationProof.
func (e *ClosureEncoding) proofIterator() *vpr.Method {
    if e.sourceMode{
        if e.proofIteratorMemo==nil{e.needProofIterator=true;e.proofIteratorMemo=e.sourceProofIterator()}
        return e.proofIteratorMemo
    }
	e.needProofIterator = true
	if e.proofIteratorMemo == nil {
		e.proofIteratorMemo = vpr.NewMethod(
			names.ClosureProofIterator,
			nil,
			[]*vpr.LocalVarDecl{vpr.NewLocalVarDecl("res", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
			[]vpr.Exp{e.proofIteratorMeasure()},
			nil,
			rt.None[*vpr.Seqn](),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
	}
	return e.proofIteratorMemo
}

// specImplementationProof encodes a spec implementation proof as:
//
//	[ args, results already initialised ]
//	[ parameters already assigned ]
//	if (*) {
//	  var numIterations: Int
//	  numIterations := proofIterator()
//	  while(numIterations > 0)
//	    decreases numIterations
//	  {
//	    inhale precondition of spec
//	    [ body ]
//	    exhale postcondition of spec
//	    numIterations := numIterations - 1
//	  }
//	  assume false
//	}
//	inhale closureImplements$[spec]([closure], [params])
func (e *ClosureEncoding) specImplementationProof(proof *in.SpecImplementationProof, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	pos, info, errT := metaOf(proof)
	src := proof.GetInfo()

	presWriters := make([]util.CodeWriter[vpr.Stmt], len(proof.Pres))
	for i, a := range proof.Pres {
		presWriters[i] = util.Map(ctx.Assertion(a), func(ass vpr.Exp) vpr.Stmt {
			aPos, aInfo, aErrT := metaOf(a)
			return vpr.NewInhale(ass, aPos, aInfo, aErrT)
		})
	}
	inhalePres := util.CodeSeqns(presWriters)

	conjunction := util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewTrueLit(vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)))
	for _, a := range proof.Posts {
		conjunction = util.FlatMap(conjunction, func(rest vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.Map(ctx.Assertion(a), func(ass vpr.Exp) vpr.Exp {
				return vpr.NewAnd(rest, ass, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
			})
		})
	}
	exhalePosts := util.Map(conjunction, func(assertions vpr.Exp) *vpr.Exhale {
		return vpr.NewExhale(assertions, pos, vpr.NoInfo, vpr.NoTrafos)
	})

	failedExhale := func(err vpr.VerificationError) (reporting.VerificationError, bool) {
		// case e@errors.ExhaleFailed(_, reason, _) if e causedBy exhalePosts.res =>
		failed, ok := err.(*vpr.ExhaleFailed)
        if e.sourceMode{
            if !ok{return nil,false}
            // ClosureEncoding.scala153 binds reason in the pattern
            // before the actual causedBy guard, then reads proof info.
            reason:=failed.Reason()
            if !reporting.ScopedSourceCausedBy(failed,exhalePosts.Res){return nil,false}
            info:=verifierInfoOf(proof)
            switch r:=reason.(type){
            case *vpr.AssertionFalse:
                return reporting.NewSpecImplementationPostconditionError(info,proof.Spec.GetInfo().Tag()).DueTo(reporting.NewAssertionFalseError(offendingInfo(r))),true
            case *vpr.InsufficientPermission:
                return reporting.NewSpecImplementationPostconditionError(info,proof.Spec.GetInfo().Tag()).DueTo(reporting.NewInsufficientPermissionError(offendingInfo(r))),true
            default:
                return reporting.NewSpecImplementationPostconditionError(info,proof.Spec.GetInfo().Tag()),true
            }
        }
		if !ok || !reporting.CausedBy(failed, exhalePosts.Res) {
			return nil, false
		}
		postErr := reporting.NewSpecImplementationPostconditionError(verifierInfoOf(proof), proof.Spec.GetInfo().Tag())
		switch reason := failed.Reason().(type) {
		case *vpr.AssertionFalse:
			return postErr.DueTo(reporting.NewAssertionFalseError(offendingInfo(reason))), true
		case *vpr.InsufficientPermission:
			return postErr.DueTo(reporting.NewInsufficientPermissionError(offendingInfo(reason))), true
		default:
			return postErr, true
		}
	}

	ifNdBool := in.NewLocalVar(freshName(ctx), in.NewBoolT(theory.ExclusiveVariable), src)
	numIterations := in.NewLocalVar(freshName(ctx), in.NewIntT(theory.ExclusiveVariable, gobrautil.UnboundedInteger), src)

	assumeNdBoolIsLow := in.NewAssume(in.NewExprAssertion(in.NewLow(ifNdBool, src), src), src)
	assumeNumIterationsIsLow := in.NewAssume(in.NewExprAssertion(in.NewLow(numIterations, src), src), src)

	declare := func(v *in.LocalVar) util.CodeWriter[util.Unit] {
		return util.CodeLocal(vpr.NewLocalVarDecl(v.Id, ctx.Typ(v.GetTyp()), pos, info, errT))
	}

	// whileStmt <- for { ... } yield vpr.While(...)
	whileWriter := func() util.CodeWriter[vpr.Stmt] {
		return util.FlatMap(ctx.Assertion(in.NewExprAssertion(in.NewGreaterCmp(numIterations, intLit(0, src), src), src)), func(numIterationsGT0 vpr.Exp) util.CodeWriter[vpr.Stmt] {
			return util.FlatMap(inhalePres, func(inhalePres *vpr.Seqn) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(ctx.Statement(proof.Body), func(body vpr.Stmt) util.CodeWriter[vpr.Stmt] {
					return util.FlatMap(exhalePosts, func(exhalePosts *vpr.Exhale) util.CodeWriter[vpr.Stmt] {
						decrease := in.NewSingleAss(in.NewAssigneeVar(numIterations), in.NewSub(numIterations, intLit(1, src), src), src)
						return util.FlatMap(ctx.Statement(decrease), func(decreaseNumIterations vpr.Stmt) util.CodeWriter[vpr.Stmt] {
							whileBody := util.Seqn([]vpr.Stmt{inhalePres, body, exhalePosts, decreaseNumIterations}, pos, info, errT)
							return util.FlatMap(ctx.Expression(in.NewLow(numIterations, src)), func(invNumIterationsIsLow vpr.Exp) util.CodeWriter[vpr.Stmt] {
								measure := in.NewNonItfTupleTerminationMeasure([]in.Node{numIterations}, in.ExprOpt{}, src)
								return util.Map(ctx.Assertion(measure), func(terminationMeasure vpr.Exp) vpr.Stmt {
									return vpr.NewWhile(numIterationsGT0, []vpr.Exp{invNumIterationsIsLow, terminationMeasure}, whileBody, pos, info, errT)
								})
							})
						})
					})
				})
			})
		})
	}

	// ifStmt <- for { ... } yield vpr.If(ndBoolTrue, ifThen, ifElse)
	ifWriter := func(ndBoolTrue vpr.Exp) util.CodeWriter[vpr.Stmt] {
		return util.FlatMap(declare(numIterations), func(util.Unit) util.CodeWriter[vpr.Stmt] {
			callIterator := in.NewFunctionCall([]*in.LocalVar{numIterations}, in.NewFunctionProxy(e.proofIterator().Name(), src), nil, src)
			return util.FlatMap(ctx.Statement(callIterator), func(assignNumIterations vpr.Stmt) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(ctx.Statement(assumeNumIterationsIsLow), func(assumeNumIterLow vpr.Stmt) util.CodeWriter[vpr.Stmt] {
					return util.Map(whileWriter(), func(whileStmt vpr.Stmt) vpr.Stmt {
						assumeFalse := vpr.NewAssume(vpr.NewFalseLit(pos, info, errT), pos, info, errT)
						ifThen := util.Seqn([]vpr.Stmt{assignNumIterations, assumeNumIterLow, whileStmt, assumeFalse}, pos, info, errT)
						ifElse := util.Nop(pos, info, errT)
						return vpr.NewIf(ndBoolTrue, ifThen, ifElse, pos, info, errT)
					})
				})
			})
		})
	}

	return util.FlatMap(declare(ifNdBool), func(util.Unit) util.CodeWriter[vpr.Stmt] {
		return util.FlatMap(ctx.Statement(assumeNdBoolIsLow), func(assumeNdLow vpr.Stmt) util.CodeWriter[vpr.Stmt] {
			return util.FlatMap(ctx.Assertion(in.NewExprAssertion(ifNdBool, src)), func(ndBoolTrue vpr.Exp) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(ifWriter(ndBoolTrue), func(ifStmt vpr.Stmt) util.CodeWriter[vpr.Stmt] {
					return util.FlatMap(ctx.Expression(in.NewClosureImplements(proof.Closure, proof.Spec, src)), func(implementsAssertion vpr.Exp) util.CodeWriter[vpr.Stmt] {
						assumeImplements := vpr.NewAssume(implementsAssertion, pos, info, errT)
						return util.Map(util.CodeErrorT(failedExhale), func(util.Unit) vpr.Stmt {
							return util.Seqn([]vpr.Stmt{assumeNdLow, ifStmt, assumeImplements}, pos, info, errT)
						})
					})
				})
			})
		})
	})
}

// ---- helpers -------------------------------------------------------------------------------------

// fullContext recovers the complete translator context from the subset that TypeEncoding methods take.
// The translator only ever passes a context.Context.
func fullContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("closure encoding applied to an incomplete translator context")
	}
	return ctx
}

// offendingInfo is Scala `reason.offendingNode.info.asInstanceOf[Source.Verifier.Info]`.
func offendingInfo(reason vpr.ErrorReason) *reporting.SourceVerifierInfo {
	return reason.OffendingNode().(vpr.Infoed).Info().(*reporting.SourceVerifierInfo)
}

// freshName is Scala `ctx.freshNames.next()`.
func freshName(ctx context.Context) string {
	name, ok := ctx.FreshNames().Next()
	if !ok {
		gobrautil.Violation("fresh name iterator exhausted")
	}
	return name
}

// intLit is Scala `in.IntLit(i)(src)` with the default kind UnboundedInteger and base Decimal.
func intLit(i int64, src reporting.ParserInfo) *in.IntLit {
	return in.NewIntLit(big.NewInt(i), gobrautil.UnboundedInteger, gobrautil.Decimal, src)
}

func(e *ClosureEncoding)proofIteratorMeasure()vpr.Exp{
 if e.sourceMode{return vpr.NewScopedSourceEmptyDecreasesTuple(vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)}
 return vpr.NewDecreasesTuple(nil,rt.None[vpr.Exp](),vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
}

func(e *ClosureEncoding)sourceProofIterator()*vpr.Method{
 name:=names.ClosureProofIterator
 args:=sourcewriterlist.Nil[*vpr.LocalVarDecl]()
 returns:=sourcewriterlist.Literal(vpr.NewLocalVarDecl("res",vpr.Int,vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos))
 pres:=sourcewriterlist.Literal(e.proofIteratorMeasure())
 posts:=sourcewriterlist.Nil[vpr.Exp]()
 body:=sourceoption.None[*vpr.Seqn]()
 // Technical runtime capability for the later original lazy
 // bodyOrAssumeFalse Vector constructor, not a Method field/source
 // argument collection. Actual canonical Vector0 singleton reused.
 canonical:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Stmt(nil)).SourceEffects()
 m,known:=vpr.NewScopedSourceLibraryMethod(name,vpr.ScopedSourceLibraryMethodFields{Args:args,Returns:returns,Pres:pres,Posts:posts,Body:body},canonical,vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
 if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source closure proofIterator Method"})};return m
}
