// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/ExpressionTranslator.scala

package silicon

import (
	"fmt"
	"math/big"
	"strconv"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// ExpressionTranslator is trait ExpressionTranslator.
type ExpressionTranslator interface {
	Is_ExpressionTranslator()
	PureFunctionSnapArgs() []Term
	IsBuiltin() bool
	SetIsBuiltin(v bool)
	Translate(toSort func(silver.Type) Sort, exp silver.Exp) Term
}

// ExpressionTranslatorBase holds the state and the concrete members of trait ExpressionTranslator.
type ExpressionTranslatorBase struct {
    sourceHeapTranslator *HeapAccessReplacingExpressionTranslator
    sourceDomainsTranslator *sourceDomainsTranslatorOwner
	rt.SelfHolder
	isBuiltin bool
}

// InitExpressionTranslator initialises the trait base and sets the self reference.
func (b *ExpressionTranslatorBase) InitExpressionTranslator(self any) {
    b.requireOrdinarySourceHeapTranslator()
	b.InitSelf(self)
}

func (*ExpressionTranslatorBase) Is_ExpressionTranslator() {}

// PureFunctionSnapArgs is `protected def pureFunctionSnapArgs: Seq[Term] = Seq(Unit)`:
// the state arguments used when translating applications of heap-independent
// (precondition-free) program functions.
func (b *ExpressionTranslatorBase) PureFunctionSnapArgs() []Term {
    b.requireOrdinarySourceHeapTranslator()
	return []Term{UnitObj}
}

func (b *ExpressionTranslatorBase) IsBuiltin() bool { b.requireOrdinarySourceHeapTranslator();return b.isBuiltin }
func (b *ExpressionTranslatorBase) SetIsBuiltin(v bool) { b.requireOrdinarySourceHeapTranslator();b.isBuiltin = v }

/* TODO: Shares a lot of code with DefaultEvaluator. Unfortunately, it doesn't seem to be easy to
 *       reuse code because the code in DefaultEvaluator uses the state whereas this one here
 *       doesn't. Of course, one could just evaluate the domains using the DefaultEvaluator - which
 *       was done before - but that is less efficient and creates lots of additional noise output
 *       in the prover log.
 */

// Translate is `protected def translate(toSort)(exp): Term`.
func (b *ExpressionTranslatorBase) Translate(toSort func(silver.Type) Sort, exp silver.Exp) Term {
    b.requireOrdinarySourceHeapTranslator()
	f := func(e silver.Exp) Term { return b.Self().(ExpressionTranslator).Translate(toSort, e) }

	translateAnySetUnExp := func(e silver.AnySetUnExp, setTerm func(Term) Term, multisetTerm func(Term) Term, anysetTypedExp silver.Exp) Term {
		switch anysetTypedExp.Typ().(type) {
		case *silver.SetType:
			return setTerm(f(e.Exp()))
		case *silver.MultisetType:
			return multisetTerm(f(e.Exp()))
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Expected a (multi)set-typed expression but found %s (%s) of sort %s",
				rt.Str(e), rt.JavaClassName("viper.silver.ast", e), rt.Str(e.Typ()))))
		}
	}

	actualTranslateAnySetBinExp := func(e silver.AnySetBinExp, setTerm func(Term, Term) Term, multisetTerm func(Term, Term) Term, anysetTypedExp silver.Exp) Term {
		switch anysetTypedExp.Typ().(type) {
		case *silver.SetType:
			return setTerm(f(e.Left()), f(e.Right()))
		case *silver.MultisetType:
			return multisetTerm(f(e.Left()), f(e.Right()))
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Expected a (multi)set-typed expression but found %s (%s) of sort %s",
				rt.Str(anysetTypedExp), rt.JavaClassName("viper.silver.ast", anysetTypedExp), rt.Str(anysetTypedExp.Typ()))))
		}
	}
	translateAnySetBinExp := func(e silver.AnySetBinExp, setTerm func(rt.Tuple2[Term, Term]) Term, multisetTerm func(rt.Tuple2[Term, Term]) Term, anysetTypedExp silver.Exp) Term {
		setFun := func(t0, t1 Term) Term { return setTerm(rt.T2[Term, Term](t0, t1)) }
		multisetFun := func(t0, t1 Term) Term { return multisetTerm(rt.T2[Term, Term](t0, t1)) }
		return actualTranslateAnySetBinExp(e, setFun, multisetFun, anysetTypedExp)
	}

	switch e := exp.(type) {
	case silver.QuantifiedExp:
		/* IMPORTANT: Keep in sync with [[DefaultEvaluator.eval]]
		 *
		 * TODO: Avoid this code duplication.
		 *
		 * TODO: In the long run, it might be better to not
		 *         1. record data while verifying a function
		 *         2. and to then translate the function using the recorded data
		 *       but to instead create the function definition axioms from the
		 *       terms that the evaluation of the function body (and the
		 *       postcondition) yielded.
		 */

		var eQuant silver.QuantifiedExp
		var qantOp Quantifier
		var eTriggers []*silver.Trigger
		switch q := e.(type) {
		case *silver.Forall:
			/* It is expected that quantifiers have already been provided with triggers,
			 * either explicitly or by using a trigger generator.
			 */
			eQuant = q
			qantOp = Forall
			eTriggers = q.Triggers()
		case *silver.Exists:
			eQuant = q
			qantOp = Exists
			eTriggers = q.Triggers()
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected quantified expression %s", rt.Str(e))))
		}

		body := eQuant.Exp()

		/** IMPORTANT: Keep in sync with [[viper.silicon.rules.evaluator.evalTrigger]] */
		translatedTriggers := rt.Map1(eTriggers, func(triggerSet *silver.Trigger) *Trigger {
			exps := rt.Map1(triggerSet.Exps(), func(trigger silver.Exp) Term {
				other := f(trigger)
				if app, ok := other.(*App); ok {
					if fun, ok := app.Applicable().(*HeapDepFun); ok {
						return app.Copy(FunctionSupporter.LimitedVersion(fun), app.Args())
					}
				}
				return other
			})
			return NewTrigger(exps)
		})

		weight := rt.None[int]()
		if w, ok := silver.Info_GetUniqueInfo[*silver.WeightedQuantifier](eQuant.Info()).Unpack(); ok {
			if w.Weight() >= 0 {
				weight = rt.Some(w.Weight())
			}
			// else TODO: We would like to emit a warning here, but don't have a reporter available.
		} else if ai, ok := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](eQuant.Info()).Unpack(); ok {
            if ai.HasScopedSourceMap1(){
                weight=sourceAnnotationWeight(ai,nil)
            } else if ai.Values().Contains("weight") {
				ws := ai.Values().Apply("weight")
				if len(ws) == 1 {
					if n, err := parseIntOption(ws[0]); err == nil && n >= 0 {
						weight = rt.Some(n)
					}
				}
				// else TODO: We would like to emit a warning here, but don't have a reporter available.
			}
		}

		var qvars []*Var
		for _, v := range eQuant.Variables() {
			qvars = append(qvars, VarObj.Apply(rt.T3[Identifier, Sort, bool](IdentifierObj.Apply(v.Name()), toSort(v.Typ()), false)))
		}
		return QuantificationObj.Apply6(qantOp, qvars, f(body), translatedTriggers, "", false, weight)

	case *silver.TrueLit:
		return TrueObj

	case *silver.FalseLit:
		return FalseObj

	case *silver.Not:
		return NotObj.Apply(f(e.Exp()))

	case *silver.And:
		return AndObj.Apply(f(e.Left()), f(e.Right()))

	case *silver.Or:
		return OrObj.Apply(f(e.Left()), f(e.Right()))

	case *silver.Implies:
		return ImpliesObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.CondExp:
		return IteObj.Apply(rt.T3[Term, Term, Term](f(e.Cond()), f(e.Thn()), f(e.Els())))

	case *silver.EqCmp:
		return EqualsObj.Apply(f(e.Left()), f(e.Right()))

	case *silver.NeCmp:
		return NotObj.Apply(EqualsObj.Apply(f(e.Left()), f(e.Right())))

	case *silver.IntLit:
		return IntLiteralObj.Apply(e.I())

	case *silver.Add:
		return PlusObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.Sub:
		return MinusObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.Mul:
		return TimesObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.Div:
		return DivObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.Mod:
		return ModObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.Minus:
		return MinusObj.Apply(rt.T2[Term, Term](IntLiteralObj.Apply(big.NewInt(0)), f(e.Exp())))

	case *silver.GeCmp:
		return AtLeastObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.GtCmp:
		return GreaterObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.LeCmp:
		return AtMostObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.LtCmp:
		return LessObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.NullLit:
		return NullObj

	case silver.AbstractLocalVar:
		return VarObj.Apply(rt.T3[Identifier, Sort, bool](IdentifierObj.Apply(e.Name()), toSort(e.Typ()), false))

	case *silver.DomainFuncApp:
		tArgs := rt.Map1(e.Args(), f)
		inSorts := rt.Map1(tArgs, func(t Term) Sort { return t.Sort() })
		outSort := toSort(e.Typ())
		id := IdentifierObj.Apply(e.Funcname())
		if !b.IsBuiltin() {
			id = IdentifierObj.Apply(e.Funcname() + "[" + rt.MkString([]Sort{outSort}, "", ",", "") + "]")
		}
		df := FunObj.Apply2(id, inSorts, outSort)
		return AppObj.Apply2(df, tArgs)

	case *silver.BackendFuncApp:
		tArgs := rt.Map1(e.Args(), f)
		inSorts := rt.Map1(tArgs, func(t Term) Sort { return t.Sort() })
		outSort := toSort(e.Typ())
		id := IdentifierObj.Apply(e.Interpretation())
		sf := SMTFunObj.Apply2(id, inSorts, outSort)
		return AppObj.Apply2(sf, tArgs)

	case *silver.FuncApp:
		// We are assuming here that only functions with empty preconditions are used.
		tArgs := rt.Concat(b.Self().(ExpressionTranslator).PureFunctionSnapArgs(), rt.Map1(e.Args(), f))
		inSorts := rt.Map1(tArgs, func(t Term) Sort { return t.Sort() })
		outSort := toSort(e.Typ())
		id := IdentifierObj.Apply(e.Funcname())
		df := HeapDepFunObj.Apply2(id, inSorts, outSort)
		return AppObj.Apply2(df, tArgs)

	/* Permissions */

	case *silver.FullPerm:
		return FullPerm

	case *silver.NoPerm:
		return NoPerm

	case *silver.FractionalPerm:
		return FractionPermObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.PermMinus:
		return PermMinusObj.Apply(rt.T2[Term, Term](NoPerm, f(e.Exp())))

	case *silver.PermAdd:
		return PermPlusObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.PermSub:
		return PermMinusObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.PermMul:
		return PermTimesObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.IntPermMul:
		return IntPermTimesObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.PermDiv:
		return PermIntDivObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.PermPermDiv:
		return PermPermDivObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.PermLeCmp:
		return AtMostObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.PermLtCmp:
		return LessObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.PermGeCmp:
		return AtLeastObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.PermGtCmp:
		return GreaterObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	/* Sequences */

	case *silver.SeqAppend:
		return SeqAppendObj.Apply(rt.T2[Term, Term](f(e.Left()), f(e.Right())))

	case *silver.SeqContains:
		return SeqInObj.Apply(rt.T2[Term, Term](f(e.S()), f(e.Elem())))

	case *silver.SeqDrop:
		return SeqDropObj.Apply(rt.T2[Term, Term](f(e.S()), f(e.N())))

	case *silver.SeqIndex:
		return SeqAtObj.Apply(rt.T2[Term, Term](f(e.S()), f(e.Idx())))

	case *silver.SeqLength:
		return SeqLengthObj.Apply(f(e.S()))

	case *silver.SeqTake:
		return SeqTakeObj.Apply(rt.T2[Term, Term](f(e.S()), f(e.N())))

	case *silver.EmptySeq:
		return SeqNilObj.Apply(toSort(e.ElemTyp()))

	case *silver.RangeSeq:
		return SeqRangedObj.Apply(rt.T2[Term, Term](f(e.Low()), f(e.High())))

	case *silver.SeqUpdate:
		return SeqUpdateObj.Apply(rt.T3[Term, Term, Term](f(e.S()), f(e.Idx()), f(e.Elem())))

	case *silver.ExplicitSeq:
		es := e.Elems()
		var acc Term = SeqSingletonObj.Apply(f(es[0]))
		for _, x := range es[1:] {
			acc = SeqAppendObj.Apply(rt.T2[Term, Term](acc, SeqSingletonObj.Apply(f(x))))
		}
		return acc

	/* Sets and multisets */

	case *silver.EmptySet:
		return EmptySetObj.Apply(toSort(e.ElemTyp()))

	case *silver.EmptyMultiset:
		return EmptyMultisetObj.Apply(toSort(e.ElemTyp()))

	case *silver.ExplicitSet:
		es := e.Elems()
		var acc Term = SingletonSetObj.Apply(f(es[0]))
		for _, x := range es[1:] {
			acc = SetAddObj.Apply(rt.T2[Term, Term](acc, f(x)))
		}
		return acc

	case *silver.ExplicitMultiset:
		es := e.Elems()
		var acc Term = SingletonMultisetObj.Apply(f(es[0]))
		for _, x := range es[1:] {
			acc = MultisetAddObj.Apply(rt.T2[Term, Term](acc, f(x)))
		}
		return acc

	case *silver.AnySetUnion:
		return translateAnySetBinExp(e,
			func(p rt.Tuple2[Term, Term]) Term { return SetUnionObj.Apply(p) },
			func(p rt.Tuple2[Term, Term]) Term { return MultisetUnionObj.Apply(p) },
			e)

	case *silver.AnySetIntersection:
		return translateAnySetBinExp(e,
			func(p rt.Tuple2[Term, Term]) Term { return SetIntersectionObj.Apply(p) },
			func(p rt.Tuple2[Term, Term]) Term { return MultisetIntersectionObj.Apply(p) },
			e)

	case *silver.AnySetSubset:
		return translateAnySetBinExp(e,
			func(p rt.Tuple2[Term, Term]) Term { return SetSubsetObj.Apply(p) },
			func(p rt.Tuple2[Term, Term]) Term { return MultisetSubsetObj.Apply(p) },
			e.Left())

	case *silver.AnySetMinus:
		return translateAnySetBinExp(e,
			func(p rt.Tuple2[Term, Term]) Term { return SetDifferenceObj.Apply(p) },
			func(p rt.Tuple2[Term, Term]) Term { return MultisetDifferenceObj.Apply(p) },
			e)

	case *silver.AnySetContains:
		return translateAnySetBinExp(e,
			func(p rt.Tuple2[Term, Term]) Term { return SetInObj.Apply(p) },
			func(p rt.Tuple2[Term, Term]) Term { return MultisetCountObj.Apply(rt.T2[Term, Term](p.F2, p.F1)) },
			e.Right())

	case *silver.AnySetCardinality:
		return translateAnySetUnExp(e,
			func(t Term) Term { return SetCardinalityObj.Apply(t) },
			func(t Term) Term { return MultisetCardinalityObj.Apply(t) },
			e.Exp())

	/* Maps */

	case *silver.ExplicitMap:
		return f(e.Desugared())

	case *silver.Maplet:
		return f(e.Desugared())

	case *silver.EmptyMap:
		return EmptyMapObj.Apply(rt.T2[Sort, Sort](toSort(e.KeyType()), toSort(e.ValueType())))

	case *silver.MapContains:
		return SetInObj.Apply(rt.T2[Term, Term](f(e.Key()), MapDomainObj.Apply(f(e.Base()))))

	case *silver.MapUpdate:
		return MapUpdateObj.Apply(rt.T3[Term, Term, Term](f(e.Base()), f(e.Key()), f(e.Value())))

	case *silver.MapCardinality:
		return MapCardinalityObj.Apply(f(e.Base()))

	case *silver.MapLookup:
		return MapLookupObj.Apply(rt.T2[Term, Term](f(e.Base()), f(e.Key())))

	case *silver.MapDomain:
		return MapDomainObj.Apply(f(e.Base()))

	case *silver.MapRange:
		return MapRangeObj.Apply(f(e.Base()))

	/* Other expressions */

	case *silver.Let:
		return LetObj.Apply2(rt.As[*Var](f(e.Variable().LocalVar())), f(e.Exp()), f(e.Body()))

	/* Unsupported (because unexpected) expressions */

	case silver.LocationAccess,
		silver.AccessPredicate,
		*silver.Old,
		*silver.LabelledOld,
		*silver.Result,
		*silver.Unfolding,
		*silver.Applying,
		*silver.InhaleExhaleExp,
		*silver.PredicateAccess,
		*silver.CurrentPerm,
		*silver.EpsilonPerm,
		*silver.WildcardPerm,
		*silver.ForPerm,
		*silver.MagicWand,
		silver.ExtensionExp:
		panic(rt.NewRuntimeException(fmt.Sprintf("Found unexpected expression %s (%s})", rt.Str(exp), rt.JavaClassName("viper.silver.ast", exp))))
	}
	panic(rt.NewMatchError(exp))
}

// parseIntOption is Scala's String.toIntOption.
func parseIntOption(s string) (int, error) {
	n, err := strconv.ParseInt(s, 10, 32)
	return int(n), err
}
