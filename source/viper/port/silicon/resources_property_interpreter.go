// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/resources/PropertyInterpreter.scala

package silicon

import (
	"fmt"
	"math/big"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// PropertyInterpreter is the abstract class of interpreters of property
// expressions. Its protected abstract type member Info is written as the
// parameter type Any: Go interfaces cannot have type members, so every member
// taking an Info takes an any and casts it (rt.As) to the interpreter's own
// Info type.
type PropertyInterpreter interface {
	Is_PropertyInterpreter()
	TrueLit() silver.Exp
	FalseLit() silver.Exp
	NullLit() silver.Exp
	NoPerm() silver.Exp
	FullPerm() silver.Exp
	WithExp() bool

	BuildPermissionAccess(chunkVariable ChunkPlaceholder, info any) rt.Tuple2[Term, rt.Option[silver.Exp]]
	BuildValueAccess(chunkVariable ChunkPlaceholder, info any) rt.Tuple2[Term, rt.Option[silver.Exp]]
	BuildAnd(left PropertyExpression[Boolean], right PropertyExpression[Boolean], info any) rt.Tuple2[Term, rt.Option[silver.Exp]]
	BuildOr(left PropertyExpression[Boolean], right PropertyExpression[Boolean], info any) rt.Tuple2[Term, rt.Option[silver.Exp]]
	BuildImplies(left PropertyExpression[Boolean], right PropertyExpression[Boolean], info any) rt.Tuple2[Term, rt.Option[silver.Exp]]
	ExtractArguments(chunkPlaceholder ChunkPlaceholder, info any) rt.Tuple2[[]Term, rt.Option[[]silver.Exp]]
	BuildPermissionLiteral(numerator *big.Int, denominator *big.Int) rt.Tuple2[Term, rt.Option[silver.Exp]]
	// BuildCheck is the erased form of the generic Scala member buildCheck[K <: IteUsableKind].
	BuildCheck(condition PropertyExpression[Boolean], thenDo PropertyExpression[IteUsableKind], otherwise PropertyExpression[IteUsableKind], info any) rt.Tuple2[Term, rt.Option[silver.Exp]]
	BuildForEach(chunkVariables []*ChunkVariable, body PropertyExpression[Boolean], pm any) rt.Tuple2[Term, rt.Option[silver.Exp]]
}

// PropertyInterpreterBase holds the state and the concrete members of the abstract class PropertyInterpreter.
type PropertyInterpreterBase struct {
 sourcePropertyInterpreter *sourceEmptyPropertyInterpreterOwner
	rt.SelfHolder
	trueLit  silver.Exp
	falseLit silver.Exp
	nullLit  silver.Exp
	noPerm   silver.Exp
	fullPerm silver.Exp
	withExp  bool
}

// InitPropertyInterpreter computes the eager vals of PropertyInterpreter.
func (b *PropertyInterpreterBase) InitPropertyInterpreter() { b.requireOrdinaryPropertyInterpreter();
	b.trueLit = silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	b.falseLit = silver.NewFalseLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	b.nullLit = silver.NewNullLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	b.noPerm = silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	b.fullPerm = silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	b.withExp = VerifierObj.Config().EnableDebugging().Apply()
}

func (b *PropertyInterpreterBase) TrueLit() silver.Exp  { b.requireOrdinaryPropertyInterpreter(); return b.trueLit }
func (b *PropertyInterpreterBase) FalseLit() silver.Exp { b.requireOrdinaryPropertyInterpreter(); return b.falseLit }
func (b *PropertyInterpreterBase) NullLit() silver.Exp  { b.requireOrdinaryPropertyInterpreter(); return b.nullLit }
func (b *PropertyInterpreterBase) NoPerm() silver.Exp   { b.requireOrdinaryPropertyInterpreter(); return b.noPerm }
func (b *PropertyInterpreterBase) FullPerm() silver.Exp { b.requireOrdinaryPropertyInterpreter(); return b.fullPerm }
func (b *PropertyInterpreterBase) WithExp() bool        { b.requireOrdinaryPropertyInterpreter(); return b.withExp }

// PropertyInterpreter_BuildPathCondition is the generic Scala member
// buildPathCondition[K <: Kind].
func PropertyInterpreter_BuildPathCondition[K Kind](self PropertyInterpreter, expression PropertyExpression[K], info any) rt.Tuple2[Term, rt.Option[silver.Exp]] { sourcePropertyInterpreterNativeGuard(self);
	switch e := expression.(type) {
	// Literals
	case *True:
		return rt.T2[Term, rt.Option[silver.Exp]](TrueObj, whenWithExp(self, func() silver.Exp { return self.TrueLit() }))
	case *False:
		return rt.T2[Term, rt.Option[silver.Exp]](FalseObj, whenWithExp(self, func() silver.Exp { return self.FalseLit() }))
	case *PermissionLiteral:
		return self.BuildPermissionLiteral(e.Numerator(), e.Denominator())
	case *Null:
		return rt.T2[Term, rt.Option[silver.Exp]](NullObj, whenWithExp(self, func() silver.Exp { return self.NullLit() }))

	// Boolean operators
	case *PropertyNot:
		r := PropertyInterpreter_BuildPathCondition[Kind](self, e.Argument(), info)
		return rt.T2[Term, rt.Option[silver.Exp]](NotObj.Apply(r.F1), r.F2.Map(func(re silver.Exp) silver.Exp {
			return silver.NewNot(re, re.Pos(), re.Info(), re.ErrT())
		}))
	case *PropertyAnd:
		return self.BuildAnd(e.Left(), e.Right(), info)
	case *PropertyOr:
		return self.BuildOr(e.Left(), e.Right(), info)
	case *PropertyImplies:
		return self.BuildImplies(e.Left(), e.Right(), info)

	// Universal operator
	case interface {
		Is_PropertyEquals()
		LeftRaw() any
		RightRaw() any
	}:
		left := rt.As[PropertyExpression[EquatableKind]](e.LeftRaw())
		right := rt.As[PropertyExpression[EquatableKind]](e.RightRaw())
		return PropertyInterpreter_BuildEquals[EquatableKind](self, left, right, info)

	// Permission operators
	case *PropertyPlus:
		return PropertyInterpreter_BuildBinary[Permission](self,
			PermPlusObj.Apply,
			func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
				return silver.NewPermAdd(e0, e1, e0.Pos(), e0.Info(), e0.ErrT())
			},
			e.Left(), e.Right(), info)
	case *PropertyMinus:
		return PropertyInterpreter_BuildBinary[Permission](self,
			PermMinusObj.Apply,
			func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
				return silver.NewPermSub(e0, e1, e0.Pos(), e0.Info(), e0.ErrT())
			},
			e.Left(), e.Right(), info)
	case *PropertyTimes:
		return PropertyInterpreter_BuildBinary[Permission](self,
			PermTimesObj.Apply,
			func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
				return silver.NewPermMul(e0, e1, e0.Pos(), e0.Info(), e0.ErrT())
			},
			e.Left(), e.Right(), info)
	case *PropertyDiv:
		return PropertyInterpreter_BuildBinary2[Permission](self,
			PermDiv.Apply,
			func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
				return silver.NewPermDiv(e0, e1, e0.Pos(), e0.Info(), e0.ErrT())
			},
			e.Left(), e.Right(), info)

	case *GreaterThanEquals:
		return PropertyInterpreter_BuildBinary[Permission](self,
			PermAtMostObj.Apply,
			func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
				return silver.NewPermLeCmp(e0, e1, e0.Pos(), e0.Info(), e0.ErrT())
			},
			e.Right(), e.Left(), info)
	case *GreaterThan:
		return PropertyInterpreter_BuildBinary[Permission](self,
			PermLessObj.Apply,
			func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
				return silver.NewPermLtCmp(e0, e1, e0.Pos(), e0.Info(), e0.ErrT())
			},
			e.Right(), e.Left(), info)
	case *LessThanEquals:
		return PropertyInterpreter_BuildBinary[Permission](self,
			PermAtMostObj.Apply,
			func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
				return silver.NewPermLeCmp(e0, e1, e0.Pos(), e0.Info(), e0.ErrT())
			},
			e.Left(), e.Right(), info)
	case *LessThan:
		return PropertyInterpreter_BuildBinary[Permission](self,
			PermLessObj.Apply,
			func(e0 silver.Exp, e1 silver.Exp) silver.Exp {
				return silver.NewPermLtCmp(e0, e1, e0.Pos(), e0.Info(), e0.ErrT())
			},
			e.Left(), e.Right(), info)

	// Chunk accessors
	case *PermissionAccess:
		return self.BuildPermissionAccess(e.Chunk(), info)
	case *ValueAccess:
		return self.BuildValueAccess(e.Chunk(), info)

	// decider / heap interaction
	case interface {
		Is_Check()
		Condition() PropertyExpression[Boolean]
		ThenDoRaw() any
		OtherwiseRaw() any
	}:
		return self.BuildCheck(e.Condition(), rt.As[PropertyExpression[IteUsableKind]](e.ThenDoRaw()), rt.As[PropertyExpression[IteUsableKind]](e.OtherwiseRaw()), info)
	case *ForEach:
		return self.BuildForEach(e.ChunkVariables(), e.Body(), info)

	// If then else
	case interface {
		Is_IfThenElse()
		Condition() PropertyExpression[Boolean]
		ThenDoRaw() any
		OtherwiseRaw() any
	}:
		return PropertyInterpreter_BuildIfThenElse[IteUsableKind](self, e.Condition(), rt.As[PropertyExpression[IteUsableKind]](e.ThenDoRaw()), rt.As[PropertyExpression[IteUsableKind]](e.OtherwiseRaw()), info)

	// The only missing cases are chunk expressions which only happen in accessors, and location expressions which
	// only happen in equality expressions and are treated separately
	default:
		panic(rt.NewRuntimeException(fmt.Sprintf("An expression of type class %s is not allowed here.", rt.JavaClassName("viper.silicon.resources", expression))))
	}
}

// whenWithExp is Option.when(self.WithExp())(e) for a lazily built expression.
func whenWithExp(self PropertyInterpreter, f func() silver.Exp) rt.Option[silver.Exp] {
	if self.WithExp() {
		return rt.Some(f())
	}
	return rt.None[silver.Exp]()
}

/*
Assures that if the left-hand side is known to be false without a prover check,

	the right-hand side is not evaluated.
*/
func (b *PropertyInterpreterBase) BuildAnd(left PropertyExpression[Boolean], right PropertyExpression[Boolean], info any) rt.Tuple2[Term, rt.Option[silver.Exp]] { b.requireOrdinaryPropertyInterpreter();
	self := b.Self().(PropertyInterpreter)
	leftCond := PropertyInterpreter_BuildPathCondition[Kind](self, left, info)
	if _, ok := leftCond.F1.(*FalseObjT); ok {
		return leftCond
	}
	leftTerm := leftCond.F1
	rightCond := PropertyInterpreter_BuildPathCondition[Kind](self, right, info)
	return rt.T2[Term, rt.Option[silver.Exp]](AndObj.Apply(leftTerm, rightCond.F1), leftCond.F2.Map(func(lc silver.Exp) silver.Exp {
		return silver.NewAnd(lc, rightCond.F2.Get(), lc.Pos(), lc.Info(), lc.ErrT())
	}))
}

/*
Assures that if the left-hand side is known to be true without a prover check,

	the right-hand side is not evaluated.
*/
func (b *PropertyInterpreterBase) BuildOr(left PropertyExpression[Boolean], right PropertyExpression[Boolean], info any) rt.Tuple2[Term, rt.Option[silver.Exp]] { b.requireOrdinaryPropertyInterpreter();
	self := b.Self().(PropertyInterpreter)
	leftCond := PropertyInterpreter_BuildPathCondition[Kind](self, left, info)
	if _, ok := leftCond.F1.(*TrueObjT); ok {
		return leftCond
	}
	leftTerm := leftCond.F1
	rightCond := PropertyInterpreter_BuildPathCondition[Kind](self, right, info)
	return rt.T2[Term, rt.Option[silver.Exp]](OrObj.Apply(leftTerm, rightCond.F1), leftCond.F2.Map(func(lc silver.Exp) silver.Exp {
		return silver.NewOr(lc, rightCond.F2.Get(), lc.Pos(), lc.Info(), lc.ErrT())
	}))
}

/*
Assures that if the left-hand side is known to be false without a prover check,

	the right-hand side is not evaluated.
*/
func (b *PropertyInterpreterBase) BuildImplies(left PropertyExpression[Boolean], right PropertyExpression[Boolean], info any) rt.Tuple2[Term, rt.Option[silver.Exp]] { b.requireOrdinaryPropertyInterpreter();
	self := b.Self().(PropertyInterpreter)
	leftCond := PropertyInterpreter_BuildPathCondition[Kind](self, left, info)
	if _, ok := leftCond.F1.(*FalseObjT); ok {
		return rt.T2[Term, rt.Option[silver.Exp]](TrueObj, whenWithExp(self, func() silver.Exp { return self.TrueLit() }))
	}
	leftTerm := leftCond.F1
	rightCond := PropertyInterpreter_BuildPathCondition[Kind](self, right, info)
	return rt.T2[Term, rt.Option[silver.Exp]](ImpliesObj.Apply(rt.T2[Term, Term](leftTerm, rightCond.F1)), leftCond.F2.Map(func(lc silver.Exp) silver.Exp {
		return silver.NewImplies(lc, rightCond.F2.Get(), lc.Pos(), lc.Info(), lc.ErrT())
	}))
}

// PropertyInterpreter_BuildEquals is the generic Scala member buildEquals[K <: EquatableKind].
func PropertyInterpreter_BuildEquals[K EquatableKind](self PropertyInterpreter, left PropertyExpression[K], right PropertyExpression[K], info any) rt.Tuple2[Term, rt.Option[silver.Exp]] { sourcePropertyInterpreterNativeGuard(self);
	if _, ok := left.(*Null); ok {
		if _, ok := right.(*Null); ok {
			return rt.T2[Term, rt.Option[silver.Exp]](TrueObj, whenWithExp(self, func() silver.Exp { return self.TrueLit() }))
		}
	}
	if l, ok := left.(*ArgumentAccess); ok {
		if _, ok := right.(*Null); ok {
			args := self.ExtractArguments(l.Chunk(), info)
			return rt.T2[Term, rt.Option[silver.Exp]](
				AndObj.Apply(rt.Map1(args.F1, func(t Term) Term { return EqualsObj.Apply(t, NullObj) })...),
				whenWithExp(self, func() silver.Exp {
					return Ast.BigAnd(rt.Map1(args.F2.Get(), func(e silver.Exp) silver.Exp {
						return silver.NewEqCmp(e, self.NullLit(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					}))
				}))
		}
	}
	if _, ok := left.(*Null); ok {
		if r, ok := right.(*ArgumentAccess); ok {
			args := self.ExtractArguments(r.Chunk(), info)
			return rt.T2[Term, rt.Option[silver.Exp]](
				AndObj.Apply(rt.Map1(args.F1, func(t Term) Term { return EqualsObj.Apply(t, NullObj) })...),
				whenWithExp(self, func() silver.Exp {
					return Ast.BigAnd(rt.Map1(args.F2.Get(), func(e silver.Exp) silver.Exp {
						return silver.NewEqCmp(e, self.NullLit(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					}))
				}))
		}
	}
	if l, ok := left.(*ArgumentAccess); ok {
		if r, ok := right.(*ArgumentAccess); ok {
			args1 := self.ExtractArguments(l.Chunk(), info)
			args2 := self.ExtractArguments(r.Chunk(), info)
			if rt.Equal(args1.F1, args2.F1) {
				// if all arguments are the same, they are definitely equal
				return rt.T2[Term, rt.Option[silver.Exp]](TrueObj, whenWithExp(self, func() silver.Exp { return self.TrueLit() }))
			}
			// else return argument-wise equal
			return rt.T2[Term, rt.Option[silver.Exp]](
				AndObj.Apply(rt.Map1(rt.Zip(args1.F1, args2.F1), func(p rt.Tuple2[Term, Term]) Term { return EqualsObj.Apply(p.F1, p.F2) })...),
				whenWithExp(self, func() silver.Exp {
					return Ast.BigAnd(rt.Map1(rt.Zip(args1.F2.Get(), args2.F2.Get()), func(p rt.Tuple2[silver.Exp, silver.Exp]) silver.Exp {
						return silver.NewEqCmp(p.F1, p.F2, p.F1.Pos(), p.F1.Info(), p.F1.ErrT())
					}))
				}))
		}
	}
	leftCond := PropertyInterpreter_BuildPathCondition[Kind](self, left, info)
	rightCond := PropertyInterpreter_BuildPathCondition[Kind](self, right, info)
	return rt.T2[Term, rt.Option[silver.Exp]](EqualsObj.Apply(leftCond.F1, rightCond.F1), leftCond.F2.Map(func(lc silver.Exp) silver.Exp {
		return silver.NewEqCmp(lc, rightCond.F2.Get(), lc.Pos(), lc.Info(), lc.ErrT())
	}))
}

func (b *PropertyInterpreterBase) BuildPermissionLiteral(numerator *big.Int, denominator *big.Int) rt.Tuple2[Term, rt.Option[silver.Exp]] { b.requireOrdinaryPropertyInterpreter();
	self := b.Self().(PropertyInterpreter)
	rt.Require(denominator.Cmp(big.NewInt(0)) != 0, func() string { return "Denominator of permission literal must not be 0" })
	n, d := numerator, denominator
	if n.Cmp(big.NewInt(0)) == 0 {
		return rt.T2[Term, rt.Option[silver.Exp]](NoPerm, whenWithExp(self, func() silver.Exp { return self.NoPerm() }))
	}
	if n.Cmp(d) == 0 {
		return rt.T2[Term, rt.Option[silver.Exp]](FullPerm, whenWithExp(self, func() silver.Exp { return self.FullPerm() }))
	}
	return rt.T2[Term, rt.Option[silver.Exp]](
		FractionPermObj.Apply(rt.T2[Term, Term](IntLiteralObj.Apply(n), IntLiteralObj.Apply(d))),
		whenWithExp(self, func() silver.Exp {
			return silver.NewFractionalPerm(
				silver.NewIntLit(n, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NewIntLit(d, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}

// PropertyInterpreter_BuildBinary is the first Scala overload of buildBinary,
// whose builder takes a pair; it wraps builder and delegates to the second overload.
func PropertyInterpreter_BuildBinary[K Kind](self PropertyInterpreter, builder func(rt.Tuple2[Term, Term]) Term, builderExp func(silver.Exp, silver.Exp) silver.Exp, left PropertyExpression[K], right PropertyExpression[K], pm any) rt.Tuple2[Term, rt.Option[silver.Exp]] { sourcePropertyInterpreterNativeGuard(self);
	wrapper := func(t0 Term, t1 Term) Term { return builder(rt.T2[Term, Term](t0, t1)) }
	return PropertyInterpreter_BuildBinary2[K](self, wrapper, builderExp, left, right, pm)
}

// PropertyInterpreter_BuildBinary2 is the second Scala overload of buildBinary.
func PropertyInterpreter_BuildBinary2[K Kind](self PropertyInterpreter, builder func(Term, Term) Term, builderExp func(silver.Exp, silver.Exp) silver.Exp, left PropertyExpression[K], right PropertyExpression[K], pm any) rt.Tuple2[Term, rt.Option[silver.Exp]] { sourcePropertyInterpreterNativeGuard(self);
	leftTerm := PropertyInterpreter_BuildPathCondition[K](self, left, pm)
	rightTerm := PropertyInterpreter_BuildPathCondition[K](self, right, pm)
	return rt.T2[Term, rt.Option[silver.Exp]](
		builder(leftTerm.F1, rightTerm.F1),
		whenWithExp(self, func() silver.Exp { return builderExp(leftTerm.F2.Get(), rightTerm.F2.Get()) }))
}

// PropertyInterpreter_BuildIfThenElse is the generic Scala member buildIfThenElse[K <: IteUsableKind].
func PropertyInterpreter_BuildIfThenElse[K IteUsableKind](self PropertyInterpreter, condition PropertyExpression[Boolean], thenDo PropertyExpression[K], otherwise PropertyExpression[K], pm any) rt.Tuple2[Term, rt.Option[silver.Exp]] { sourcePropertyInterpreterNativeGuard(self);
	conditionTerm := PropertyInterpreter_BuildPathCondition[Kind](self, condition, pm)
	thenDoTerm := PropertyInterpreter_BuildPathCondition[K](self, thenDo, pm)
	otherwiseTerm := PropertyInterpreter_BuildPathCondition[K](self, otherwise, pm)
	return rt.T2[Term, rt.Option[silver.Exp]](
		IteObj.Apply(rt.T3[Term, Term, Term](conditionTerm.F1, thenDoTerm.F1, otherwiseTerm.F1)),
		conditionTerm.F2.Map(func(ct silver.Exp) silver.Exp {
			return silver.NewAnd(
				silver.NewImplies(ct, thenDoTerm.F2.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NewImplies(silver.NewNot(ct, silver.NoPosition, silver.NoInfo, silver.NoTrafos), otherwiseTerm.F2.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}))
}
