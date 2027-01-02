// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/combinators/FinalTypeEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Translation notes (behaviour preserved):
//   - Scala `class FinalTypeEncoding(te: TypeEncoding) extends TypeEncoding` is a wrapper whose every
//     method is `te.m(ctx) orElse expectedMatch("...")` (guaranteed results) or plain `te.m(ctx)`
//     (results not guaranteed). It embeds TypeEncodingImpl only to satisfy the interface; every
//     method that the Scala class overrides is overridden here and delegates to te.
//   - Scala `expectedMatch(name): Any ==> Nothing` matches on the runtime shape of its argument. Go has
//     one generic expectedMatch whose type switch has the same cases in the same order. The tuple
//     domains are the named triples/pairs of translator/util: a triple is `(x, y, z)`; the 2-tuples
//     (low, addressFootprint) match no tuple pattern in the Scala source and fall to `case n`.
//     The messages are verbatim except that `${x.getClass}` is the Go type of the node.
//   - `Violation.violation` returns Nothing: gobrautil.Violation panics.
//   - Scala `orElse { _ => identity }` on the extension functions is a total fallback returning the
//     value unchanged.

package combinators

import (
	"fmt"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// FinalTypeEncoding throws an error if a partial function that is expected to be defined on all
// inputs is not defined on an input.
type FinalTypeEncoding struct {
	TypeEncodingImpl

	te TypeEncoding
}

// NewFinalTypeEncoding mirrors `new FinalTypeEncoding(te)`.
func NewFinalTypeEncoding(te TypeEncoding) *FinalTypeEncoding{return newFinalTypeEncoding(te,false)}
// Actual selected final owner has the source final invariant/contract
// methods. Do not select their diagnostic law by probing a table or
// deriving it from an arbitrary context.
func NewScopedSourceFinalTypeEncoding(te TypeEncoding)*FinalTypeEncoding{return newFinalTypeEncoding(te,true)}
func newFinalTypeEncoding(te TypeEncoding,sourceMode bool)*FinalTypeEncoding{
	f := &FinalTypeEncoding{te: te}
    f.sourceCausedBy=sourceMode
	f.Self = f
	return f
}

// ScopedSourceWriterOwner identifies the actual selected final encoding.
// This does not select a source Writer without the retained concrete Context.
func (f *FinalTypeEncoding) ScopedSourceWriterOwner() bool {
    return f != nil && f.sourceCausedBy
}

// ---- runtime errors (Scala private def expectedMatch(name: String): Any ==> Nothing) ---------------

// classOf is Scala `x.getClass` in the violation messages: the Go type of the node.
func classOf(x any) string { return fmt.Sprintf("%T", x) }

// expectedMatch is a runtime error if a match was expected.
func expectedMatch[X, Y any](name string) rt.PF[X, Y] {
	return func(arg X) (Y, bool) {
		switch n := any(arg).(type) {
		case in.Expr:
			// case x: in.Expr
			gobrautil.Violation(fmt.Sprintf("Node %s (%s) :: %s did not match with any implemented case of %s. ",
				n.String(), classOf(n), n.GetTyp().String(), name))
		case rt.Tuple3[in.Assignee, in.Expr, in.Node]:
			// case (x: in.Assignee, y, z)
			gobrautil.Violation(fmt.Sprintf("Node (%s (%s) :: %s, %s, %s) did not match with any implemented case of %s. ",
				n.F1.String(), classOf(n.F1), in.AssigneeOp(n.F1).GetTyp().String(), n.F2.String(), n.F3.String(), name))
		case rt.Tuple3[in.Expr, in.Expr, in.Node]:
			// case (x: in.Expr, y, z)
			gobrautil.Violation(fmt.Sprintf("Node (%s (%s) :: %s, %s, %s) did not match with any implemented case of %s. ",
				n.F1.String(), classOf(n.F1), n.F1.GetTyp().String(), n.F2.String(), n.F3.String(), name))
		case rt.Tuple2[in.Expr, in.Node]:
			// case n, for the 2-tuple (in.Expr, in.Node)
			gobrautil.Violation(fmt.Sprintf("Node (%s,%s) (%s) did not match with any implemented case of %s. ",
				n.F1.String(), n.F2.String(), classOf(n), name))
		case rt.Tuple2[in.Location, in.Expr]:
			// case n, for the 2-tuple (in.Location, in.Expr)
			gobrautil.Violation(fmt.Sprintf("Node (%s,%s) (%s) did not match with any implemented case of %s. ",
				n.F1.String(), n.F2.String(), classOf(n), name))
		default:
			// case n
			gobrautil.Violation(fmt.Sprintf("Node %s (%s) did not match with any implemented case of %s. ",
				scalaToString(n), classOf(n), name))
		}
		panic("unreachable") // Scala Nothing
	}
}

// expectedMatchFunction is expectedMatch as a util.PartialFunction: it is defined everywhere (its last
// Scala case is `case n`) and its body always raises the Violation.
func expectedMatchFunction[X, Y any](name string) util.PartialFunction[X, Y] {
	raise := expectedMatch[X, Y](name)
	return util.NewPartialFunction(
		func(X) bool { return true },
		func(x X) Y { return util.MustApply(raise, x) },
	)
}

// ---- Scala overrides -------------------------------------------------------------------------------

// Finalize is override def finalize(addMemberFn: vpr.Member => Unit): Unit = te.finalize(addMemberFn)
func (f *FinalTypeEncoding) Finalize(addMemberFn func(vpr.Member)) {
	f.te.Finalize(addMemberFn)
}

// VarPrecondition: a result is not guaranteed.
func (f *FinalTypeEncoding) VarPrecondition(ctx Context) rt.PF[*in.ParameterIn, util.MemberWriter[vpr.Exp]] {
	return f.te.VarPrecondition(ctx)
}

// VarPostcondition: a result is not guaranteed.
func (f *FinalTypeEncoding) VarPostcondition(ctx Context) rt.PF[*in.ParameterOut, util.MemberWriter[vpr.Exp]] {
	return f.te.VarPostcondition(ctx)
}

// Typ: a result is guaranteed.
func (f *FinalTypeEncoding) Typ(ctx Context) util.PartialFunction[in.Type, vpr.Type] {
	return util.PartialFunctionOrElse(f.te.Typ(ctx), expectedMatchFunction[in.Type, vpr.Type]("typ"))
}

// Variable: a result is guaranteed.
func (f *FinalTypeEncoding) Variable(ctx Context) util.PartialFunction[in.BodyVar, *vpr.LocalVarDecl] {
	return util.PartialFunctionOrElse(f.te.Variable(ctx), expectedMatchFunction[in.BodyVar, *vpr.LocalVarDecl]("variable"))
}

// Method: a result is guaranteed.
func (f *FinalTypeEncoding) Method(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Method]] {
	return orElse(f.te.Method(ctx), expectedMatch[in.Member, util.MemberWriter[*vpr.Method]]("method"))
}

// Function: a result is guaranteed.
func (f *FinalTypeEncoding) Function(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Function]] {
	return orElse(f.te.Function(ctx), expectedMatch[in.Member, util.MemberWriter[*vpr.Function]]("function"))
}

// Predicate: a result is guaranteed.
func (f *FinalTypeEncoding) Predicate(ctx Context) rt.PF[in.Member, util.MemberWriter[*vpr.Predicate]] {
	return orElse(f.te.Predicate(ctx), expectedMatch[in.Member, util.MemberWriter[*vpr.Predicate]]("predicate"))
}

// GlobalVarDeclaration: a result is guaranteed.
func (f *FinalTypeEncoding) GlobalVarDeclaration(ctx Context) rt.PF[in.Member, util.MemberWriter[[]*vpr.Function]] {
	return orElse(f.te.GlobalVarDeclaration(ctx), expectedMatch[in.Member, util.MemberWriter[[]*vpr.Function]]("globalVarDeclaration"))
}

// Member: a result is guaranteed.
func (f *FinalTypeEncoding) Member(ctx Context) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]] {
	return orElse(f.te.Member(ctx), expectedMatch[in.Member, util.MemberWriter[[]vpr.Member]]("member"))
}

// Initialization: a result is guaranteed.
func (f *FinalTypeEncoding) Initialization(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Stmt]] {
	return orElse(f.te.Initialization(ctx), expectedMatch[in.Location, util.CodeWriter[vpr.Stmt]]("initialization"))
}

// Assignment: a result is guaranteed.
func (f *FinalTypeEncoding) Assignment(ctx Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] {
	return orElse(f.te.Assignment(ctx), expectedMatch[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]]("assignment"))
}

// Equal: a result is guaranteed.
func (f *FinalTypeEncoding) Equal(ctx Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return orElse(f.te.Equal(ctx), expectedMatch[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]]("equal"))
}

// GoEqual: a result is guaranteed. (The Scala source passes "equal", not "goEqual".)
func (f *FinalTypeEncoding) GoEqual(ctx Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return orElse(f.te.GoEqual(ctx), expectedMatch[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]]("equal"))
}

// Low: a result is guaranteed.
func (f *FinalTypeEncoding) Low(ctx Context) rt.PF[rt.Tuple2[in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return orElse(f.te.Low(ctx), expectedMatch[rt.Tuple2[in.Expr, in.Node], util.CodeWriter[vpr.Exp]]("low"))
}

// Expression: a result is guaranteed.
func (f *FinalTypeEncoding) Expression(ctx Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	return orElse(f.te.Expression(ctx), expectedMatch[in.Expr, util.CodeWriter[vpr.Exp]]("expression"))
}

// TriggerExpr: a result is guaranteed.
func (f *FinalTypeEncoding) TriggerExpr(ctx Context) util.PartialFunction[in.TriggerExpr, util.CodeWriter[vpr.Exp]] {
	return util.PartialFunctionOrElse(f.te.TriggerExpr(ctx), expectedMatchFunction[in.TriggerExpr, util.CodeWriter[vpr.Exp]]("trigger expression"))
}

// Assertion: a result is guaranteed.
func (f *FinalTypeEncoding) Assertion(ctx Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	return orElse(f.te.Assertion(ctx), expectedMatch[in.Assertion, util.CodeWriter[vpr.Exp]]("assertion"))
}

// Reference: a result is guaranteed.
func (f *FinalTypeEncoding) Reference(ctx Context) rt.PF[in.Location, util.CodeWriter[vpr.Exp]] {
	return orElse(f.te.Reference(ctx), expectedMatch[in.Location, util.CodeWriter[vpr.Exp]]("reference"))
}

// AddressFootprint: a result is guaranteed.
func (f *FinalTypeEncoding) AddressFootprint(ctx Context) rt.PF[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]] {
	return orElse(f.te.AddressFootprint(ctx), expectedMatch[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]]("addressFootprint"))
}

// IsComparable: a result is guaranteed.
func (f *FinalTypeEncoding) IsComparable(ctx Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	return orElse(f.te.IsComparable(ctx), expectedMatch[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]]("isComparable"))
}

// Statement: a result is guaranteed.
func (f *FinalTypeEncoding) Statement(ctx Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	return orElse(f.te.Statement(ctx), expectedMatch[in.Stmt, util.CodeWriter[vpr.Stmt]]("statement"))
}

// BuiltInMethod: a result is guaranteed. (The Scala source passes "built-in method" for all four.)
func (f *FinalTypeEncoding) BuiltInMethod(ctx Context) rt.PF[*in.BuiltInMethod, in.MethodMember] {
	return orElse(f.te.BuiltInMethod(ctx), expectedMatch[*in.BuiltInMethod, in.MethodMember]("built-in method"))
}

// BuiltInFunction: a result is guaranteed.
func (f *FinalTypeEncoding) BuiltInFunction(ctx Context) rt.PF[*in.BuiltInFunction, in.FunctionMember] {
	return orElse(f.te.BuiltInFunction(ctx), expectedMatch[*in.BuiltInFunction, in.FunctionMember]("built-in method"))
}

// BuiltInFPredicate: a result is guaranteed.
func (f *FinalTypeEncoding) BuiltInFPredicate(ctx Context) rt.PF[*in.BuiltInFPredicate, *in.FPredicate] {
	return orElse(f.te.BuiltInFPredicate(ctx), expectedMatch[*in.BuiltInFPredicate, *in.FPredicate]("built-in method"))
}

// BuiltInMPredicate: a result is guaranteed.
func (f *FinalTypeEncoding) BuiltInMPredicate(ctx Context) rt.PF[*in.BuiltInMPredicate, *in.MPredicate] {
	return orElse(f.te.BuiltInMPredicate(ctx), expectedMatch[*in.BuiltInMPredicate, *in.MPredicate]("built-in method"))
}

// ---- extensions: te.m(ctx) orElse { _ => identity } ------------------------------------------------

// identity is Scala `{ _ => identity }`: a total fallback returning the value unchanged.
func identity[X any]() Extension[X] {
	return func(x X) X { return x }
}

// ExtendMethod: override def extendMethod(ctx) = te.extendMethod(ctx) orElse { _ => identity }
func (f *FinalTypeEncoding) ExtendMethod(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Method]]] {
	return orElseTotal(f.te.ExtendMethod(ctx), identity[util.MemberWriter[*vpr.Method]]())
}

// ExtendFunction: override def extendFunction(ctx) = te.extendFunction(ctx) orElse { _ => identity }
func (f *FinalTypeEncoding) ExtendFunction(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Function]]] {
	return orElseTotal(f.te.ExtendFunction(ctx), identity[util.MemberWriter[*vpr.Function]]())
}

// ExtendPredicate: override def extendPredicate(ctx) = te.extendPredicate(ctx) orElse { _ => identity }
func (f *FinalTypeEncoding) ExtendPredicate(ctx Context) rt.PF[in.Member, Extension[util.MemberWriter[*vpr.Predicate]]] {
	return orElseTotal(f.te.ExtendPredicate(ctx), identity[util.MemberWriter[*vpr.Predicate]]())
}

// ExtendExpression: override def extendExpression(ctx) = te.extendExpression(ctx) orElse { _ => identity }
func (f *FinalTypeEncoding) ExtendExpression(ctx Context) rt.PF[in.Expr, Extension[util.CodeWriter[vpr.Exp]]] {
	return orElseTotal(f.te.ExtendExpression(ctx), identity[util.CodeWriter[vpr.Exp]]())
}

// ExtendAssertion: override def extendAssertion(ctx) = te.extendAssertion(ctx) orElse { _ => identity }
func (f *FinalTypeEncoding) ExtendAssertion(ctx Context) rt.PF[in.Assertion, Extension[util.CodeWriter[vpr.Exp]]] {
	return orElseTotal(f.te.ExtendAssertion(ctx), identity[util.CodeWriter[vpr.Exp]]())
}

// ExtendStatement: override def extendStatement(ctx) = te.extendStatement(ctx) orElse { _ => identity }
func (f *FinalTypeEncoding) ExtendStatement(ctx Context) rt.PF[in.Stmt, Extension[util.CodeWriter[vpr.Stmt]]] {
	return orElseTotal(f.te.ExtendStatement(ctx), identity[util.CodeWriter[vpr.Stmt]]())
}

// orElseTotal is Scala `f orElse { _ => dflt }`: f where defined, otherwise the constant dflt.
func orElseTotal[X, Y any](f rt.PF[X, Y], dflt Y) rt.PF[X, Y] {
	return func(x X) (Y, bool) {
		if y, ok := f(x); ok {
			return y, true
		}
		return dflt, true
	}
}

// Note on Scala's `allocate`, `value`, `invariant`, `precondition`, `postcondition`, the `final*`
// methods and `extendGlobalVarDeclaration`: the Scala FinalTypeEncoding overrides none of them, so
// they keep the TypeEncoding trait bodies (inherited from TypeEncodingImpl), which dispatch through
// Self and thus through the overrides above.

var _ TypeEncoding = (*FinalTypeEncoding)(nil)
