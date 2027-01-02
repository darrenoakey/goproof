// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Port of TypeEncodingCombiner.scala.
package combinators

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// typeEncodingCombiner keeps the selection policy separate from the typed
// partial functions. Defaults are considered only when no primary applies.
type typeEncodingCombiner struct {
	TypeEncodingImpl
	encodings []TypeEncoding
	defaults []TypeEncoding
	safe bool
}

func initializeCombiner(c *typeEncodingCombiner, encodings, defaults []TypeEncoding, safe bool, self TypeEncoding) {
	c.encodings = append([]TypeEncoding(nil), encodings...)
	c.defaults = append([]TypeEncoding(nil), defaults...)
	c.safe = safe
	c.Self = self
}

func combineEncodings[X, Y any](c *typeEncodingCombiner, get func(TypeEncoding) rt.PF[X, Y]) rt.PF[X, Y] {
	if c.safe {
		return orElse(SafeCombine(c.encodings, get), SafeCombine(c.defaults, get))
	}
	return orElse(SequentialCombine(c.encodings, get), SequentialCombine(c.defaults, get))
}

// combinePartialFunctions is combineEncodings for encodings given as util.PartialFunction.
func combinePartialFunctions[X, Y any](c *typeEncodingCombiner, get func(TypeEncoding) util.PartialFunction[X, Y]) util.PartialFunction[X, Y] {
	if c.safe {
		return util.PartialFunctionOrElse(SafeCombinePartialFunctions(c.encodings, get), SafeCombinePartialFunctions(c.defaults, get))
	}
	return util.PartialFunctionOrElse(SequentialCombinePartialFunctions(c.encodings, get), SequentialCombinePartialFunctions(c.defaults, get))
}

// orElse is Scala `f orElse g`: f where defined, otherwise g.
func orElse[X, Y any](f, g rt.PF[X, Y]) rt.PF[X, Y] {
	return func(x X) (Y, bool) {
		if y, ok := f(x); ok {
			return y, true
		}
		return g(x)
	}
}

// partialFuncToFunction adapts rt.PF (func form) to util.PartialFunction. An rt.PF has no separate
// guard, so IsDefinedAt runs the body; Typ must therefore never be adapted through it.
func partialFuncToFunction[X, Y any](f rt.PF[X, Y]) util.PartialFunction[X, Y] {
	return partialFuncAdapter[X, Y]{f: f}
}

type partialFuncAdapter[X, Y any] struct{ f rt.PF[X, Y] }

func (a partialFuncAdapter[X, Y]) IsDefinedAt(x X) bool {
	_, ok := a.f(x)
	return ok
}
func (a partialFuncAdapter[X, Y]) Apply(x X) Y { return util.MustApply(a.f, x) }
func (a partialFuncAdapter[X, Y]) ApplyOrElse(x X, fallback func(X) Y) Y {
	if y, ok := a.f(x); ok {
		return y
	}
	return fallback(x)
}
func (a partialFuncAdapter[X, Y]) Lift() func(X) (Y, bool) { return a.f }

// functionToPartialFunc adapts util.PartialFunction to the func form through its Lift.
func functionToPartialFunc[X, Y any](p util.PartialFunction[X, Y]) rt.PF[X, Y] {
	return p.Lift()
}

// extender is Scala `protected[combinators] def extender[X, Y](get: TypeEncoding => (X ==> (Y => Y))): X ==> (Y => Y)`:
//
//	case x =>
//	  val functions = encodings.flatMap(get(_).unapply(x))
//	  (y: Y) => functions.foldLeft(y){ case (r,f) => f(r) }
//
// It is total (always defined); only `encodings` contribute, never `defaults`.
func extender[X, Y any](c *typeEncodingCombiner, get func(TypeEncoding) rt.PF[X, Extension[Y]]) rt.PF[X, Extension[Y]] {
	return func(x X) (Extension[Y], bool) {
		var functions []Extension[Y]
		for _, enc := range c.encodings {
			if f, ok := get(enc)(x); ok {
				functions = append(functions, f)
			}
		}
		return func(y Y) Y {
			r := y
			for _, f := range functions {
				r = f(r)
			}
			return r
		}, true
	}
}

// Finalize is Scala override def finalize(addMemberFn: vpr.Member => Unit): Unit =
// encodings.foreach(_.finalize(addMemberFn)); defaults.foreach(_.finalize(addMemberFn))
func (c *typeEncodingCombiner) Finalize(addMemberFn func(vpr.Member)) {
	for _, enc := range c.encodings {
		enc.Finalize(addMemberFn)
	}
	for _, d := range c.defaults {
		d.Finalize(addMemberFn)
	}
}

// Typ is override def typ(ctx: Context) = combiner(_.typ(ctx)).
func (c *typeEncodingCombiner) Typ(ctx Context) util.PartialFunction[in.Type, vpr.Type] {
	return combinePartialFunctions(c, func(te TypeEncoding) util.PartialFunction[in.Type, vpr.Type] { return te.Typ(ctx) })
}

// Variable is override def variable(ctx: Context) = combiner(_.variable(ctx)).
func (c *typeEncodingCombiner) Variable(ctx Context) util.PartialFunction[in.BodyVar, *vpr.LocalVarDecl] {
	return combinePartialFunctions(c, func(te TypeEncoding) util.PartialFunction[in.BodyVar, *vpr.LocalVarDecl] { return te.Variable(ctx) })
}

// Method is override def method(ctx: Context) = combiner(_.method(ctx)).
func (c *typeEncodingCombiner) Method(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Method]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Member, util.MemberWriter[*vpr.Method]] { return te.Method(ctx) })
}

// Function is override def function(ctx: Context) = combiner(_.function(ctx)).
func (c *typeEncodingCombiner) Function(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Function]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Member, util.MemberWriter[*vpr.Function]] { return te.Function(ctx) })
}

// Predicate is override def predicate(ctx: Context) = combiner(_.predicate(ctx)).
func (c *typeEncodingCombiner) Predicate(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Predicate]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Member, util.MemberWriter[*vpr.Predicate]] { return te.Predicate(ctx) })
}

// Member is override def member(ctx: Context) = combiner(_.member(ctx)).
func (c *typeEncodingCombiner) Member(ctx Context) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]] { return te.Member(ctx) })
}

// VarPrecondition is override def varPrecondition(ctx: Context) = combiner(_.varPrecondition(ctx)).
func (c *typeEncodingCombiner) VarPrecondition(ctx Context) rt.PF[*in.ParameterIn, util.MemberWriter[vpr.Exp]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[*in.ParameterIn, util.MemberWriter[vpr.Exp]] { return te.VarPrecondition(ctx) })
}

// VarPostcondition is override def varPostcondition(ctx: Context) = combiner(_.varPostcondition(ctx)).
func (c *typeEncodingCombiner) VarPostcondition(ctx Context) rt.PF[*in.ParameterOut, util.MemberWriter[vpr.Exp]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[*in.ParameterOut, util.MemberWriter[vpr.Exp]] { return te.VarPostcondition(ctx) })
}

// Initialization is override def initialization(ctx: Context) = combiner(_.initialization(ctx)).
func (c *typeEncodingCombiner) Initialization(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Stmt]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Location, util.CodeWriter[vpr.Stmt]] { return te.Initialization(ctx) })
}

// Assignment is override def assignment(ctx: Context) = combiner(_.assignment(ctx)).
func (c *typeEncodingCombiner) Assignment(ctx Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] { return te.Assignment(ctx) })
}

// Equal is override def equal(ctx: Context) = combiner(_.equal(ctx)).
func (c *typeEncodingCombiner) Equal(ctx Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] { return te.Equal(ctx) })
}

// GoEqual is override def goEqual(ctx: Context) = combiner(_.goEqual(ctx)).
func (c *typeEncodingCombiner) GoEqual(ctx Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] { return te.GoEqual(ctx) })
}

// Low is override def low(ctx: Context) = combiner(_.low(ctx)).
func (c *typeEncodingCombiner) Low(ctx Context) rt.PF[rt.Tuple2[in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[rt.Tuple2[in.Expr, in.Node], util.CodeWriter[vpr.Exp]] { return te.Low(ctx) })
}

// Expression is override def expression(ctx: Context) = combiner(_.expression(ctx)).
func (c *typeEncodingCombiner) Expression(ctx Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] { return te.Expression(ctx) })
}

// TriggerExpr is override def triggerExpr(ctx: Context) = combiner(_.triggerExpr(ctx)).
func (c *typeEncodingCombiner) TriggerExpr(ctx Context) util.PartialFunction[in.TriggerExpr, util.CodeWriter[vpr.Exp]] {
	return combinePartialFunctions(c, func(te TypeEncoding) util.PartialFunction[in.TriggerExpr, util.CodeWriter[vpr.Exp]] { return te.TriggerExpr(ctx) })
}

// Assertion is override def assertion(ctx: Context) = combiner(_.assertion(ctx)).
func (c *typeEncodingCombiner) Assertion(ctx Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] { return te.Assertion(ctx) })
}

// Reference is override def reference(ctx: Context) = combiner(_.reference(ctx)).
func (c *typeEncodingCombiner) Reference(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Exp]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Location, util.CodeWriter[vpr.Exp]] { return te.Reference(ctx) })
}

// AddressFootprint is override def addressFootprint(ctx: Context) = combiner(_.addressFootprint(ctx)).
func (c *typeEncodingCombiner) AddressFootprint(ctx Context) rt.PF[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]] { return te.AddressFootprint(ctx) })
}

// IsComparable is override def isComparable(ctx: Context) = combiner(_.isComparable(ctx)).
func (c *typeEncodingCombiner) IsComparable(ctx Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] { return te.IsComparable(ctx) })
}

// Statement is override def statement(ctx: Context) = combiner(_.statement(ctx)).
func (c *typeEncodingCombiner) Statement(ctx Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] { return te.Statement(ctx) })
}

// BuiltInMethod is override def builtInMethod(ctx: Context) = combiner(_.builtInMethod(ctx)).
func (c *typeEncodingCombiner) BuiltInMethod(ctx Context) rt.PF[*in.BuiltInMethod, in.MethodMember] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[*in.BuiltInMethod, in.MethodMember] { return te.BuiltInMethod(ctx) })
}

// BuiltInFunction is override def builtInFunction(ctx: Context) = combiner(_.builtInFunction(ctx)).
func (c *typeEncodingCombiner) BuiltInFunction(ctx Context) rt.PF[*in.BuiltInFunction, in.FunctionMember] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[*in.BuiltInFunction, in.FunctionMember] { return te.BuiltInFunction(ctx) })
}

// BuiltInFPredicate is override def builtInFPredicate(ctx: Context) = combiner(_.builtInFPredicate(ctx)).
func (c *typeEncodingCombiner) BuiltInFPredicate(ctx Context) rt.PF[*in.BuiltInFPredicate, *in.FPredicate] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[*in.BuiltInFPredicate, *in.FPredicate] { return te.BuiltInFPredicate(ctx) })
}

// BuiltInMPredicate is override def builtInMPredicate(ctx: Context) = combiner(_.builtInMPredicate(ctx)).
func (c *typeEncodingCombiner) BuiltInMPredicate(ctx Context) rt.PF[*in.BuiltInMPredicate, *in.MPredicate] {
	return combineEncodings(c, func(te TypeEncoding) rt.PF[*in.BuiltInMPredicate, *in.MPredicate] { return te.BuiltInMPredicate(ctx) })
}

// ExtendMethod is override def extendMethod(ctx: Context) = extender(_.extendMethod(ctx)).
func (c *typeEncodingCombiner) ExtendMethod(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Method]]] {
	return extender(c, func(te TypeEncoding) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Method]]] { return te.ExtendMethod(ctx) })
}

// ExtendFunction is override def extendFunction(ctx: Context) = extender(_.extendFunction(ctx)).
func (c *typeEncodingCombiner) ExtendFunction(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Function]]] {
	return extender(c, func(te TypeEncoding) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Function]]] { return te.ExtendFunction(ctx) })
}

// ExtendPredicate is override def extendPredicate(ctx: Context) = extender(_.extendPredicate(ctx)).
func (c *typeEncodingCombiner) ExtendPredicate(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Predicate]]] {
	return extender(c, func(te TypeEncoding) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Predicate]]] { return te.ExtendPredicate(ctx) })
}

// ExtendExpression is override def extendExpression(ctx: Context) = extender(_.extendExpression(ctx)).
func (c *typeEncodingCombiner) ExtendExpression(ctx Context) rt.PF[in.Expr, Extension[util.CodeWriter[vpr.Exp]]] {
	return extender(c, func(te TypeEncoding) rt.PF[in.Expr, Extension[util.CodeWriter[vpr.Exp]]] { return te.ExtendExpression(ctx) })
}

// ExtendAssertion is override def extendAssertion(ctx: Context) = extender(_.extendAssertion(ctx)).
func (c *typeEncodingCombiner) ExtendAssertion(ctx Context) rt.PF[in.Assertion, Extension[util.CodeWriter[vpr.Exp]]] {
	return extender(c, func(te TypeEncoding) rt.PF[in.Assertion, Extension[util.CodeWriter[vpr.Exp]]] { return te.ExtendAssertion(ctx) })
}

// ExtendStatement is override def extendStatement(ctx: Context) = extender(_.extendStatement(ctx)).
func (c *typeEncodingCombiner) ExtendStatement(ctx Context) rt.PF[in.Stmt, Extension[util.CodeWriter[vpr.Stmt]]] {
	return extender(c, func(te TypeEncoding) rt.PF[in.Stmt, Extension[util.CodeWriter[vpr.Stmt]]] { return te.ExtendStatement(ctx) })
}

// Note on Scala's `allocate`, `value`, `invariant`, `precondition`, `postcondition` and the `final*`
// methods: the Scala TypeEncodingCombiner overrides none of them, so they keep the TypeEncoding
// trait bodies. Those bodies are inherited here from TypeEncodingImpl and dispatch through Self.
// The constructors of the concrete combiners therefore set Self to the outermost combiner.

var _ TypeEncoding = (*typeEncodingCombiner)(nil)
