// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/context/Context.scala.
//
// Provisional dependencies (unported, not yet present under port/src; import paths
// agreed with the integration owner conv-23c4e6eb4a1fdd63):
//   - gobra-direct/ast/ast_internal                      (Scala viper.gobra.ast.internal._ and `in`;
//                                                     LookupTable, FunctionMember, MethodMember,
//                                                     MPredicate, FPredicate, BuiltIn* members)
//   - gobra-direct/translator/encodings/combinators  (Scala DefaultEncoding, TypeEncoding)
//   - gobra-direct/translator/util                   (Scala ViperWriter CodeWriter, MemberWriter; Either)
//   - gobra-direct/translator/library/*              (arrays, conditions, equality, fields, fixpoints,
//                                                     multiplicity, options, slices, tos, tuples, unknowns)
//   - gobra-direct/viper/silver                      (Scala viper.silver.ast, `vpr`; flat Viper port)
//
// Interface assumptions (recorded, not stubbed):
//   - Scala protected members are exported in Go (TypeEncoding, InternalFreshNames) because
//     Go cannot express protected access across packages.
//   - Scala overloads of lookup(...) become LookupDefinedT, LookupFunction, LookupMethod,
//     LookupMPredicate, LookupFPredicate; Go has no overloading.
//   - Scala Option[X] returns become (X, bool); Scala Either[Boolean, X] becomes util.Either[bool, X].
//   - Scala default arguments of the copy constructor `:=` become ContextOptions with nil meaning
//     "keep the current value" (the defaults in Scala are the current values of this Context).
//   - The concrete Scala `finalize(col)` is a free function FinalizeContext, since an interface
//     cannot provide a method body.
//   - Scala trait FreshNameIterator is FreshNameIterator, an interface embedding iterator-style methods.
package context

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/library/arrays"
	"gobra-direct/translator/library/conditions"
	"gobra-direct/translator/library/equality"
	"gobra-direct/translator/library/fields"
	"gobra-direct/translator/library/fixpoints"
	"gobra-direct/translator/library/multiplicity"
	"gobra-direct/translator/library/options"
	"gobra-direct/translator/library/slices"
	"gobra-direct/translator/library/tos"
	"gobra-direct/translator/library/tuples"
	"gobra-direct/translator/library/unknowns"
	"gobra-direct/translator/util"
	vpr "gobra-direct/viper/silver"
)

// FreshNameIterator mirrors trait Context.FreshNameIterator extends Iterator[String].
type FreshNameIterator = combinators.FreshNameIterator

// ContextOptions carries the copy-constructor overrides of Scala `:=`. A nil field keeps
// the value of the current Context, which is the Scala default-argument behaviour.
type ContextOptions struct {
	Field                    fields.Fields
	Array                    arrays.Arrays
	SeqToSet                 tos.SeqToSet
	SeqToMultiset            tos.SeqToMultiset
	SeqMultiplicity          multiplicity.SeqMultiplicity
	Option                   options.Options
	OptionToSeq              tos.OptionToSeq
	Slice                    slices.Slices
	Fixpoint                 fixpoints.Fixpoint
	Tuple                    tuples.Tuples
	Equality                 equality.Equality
	Condition                conditions.Conditions
	UnknownValue             unknowns.UnknownValues
	TypeEncoding             combinators.TypeEncoding
	DefaultEncoding          combinators.DefaultEncoding
	InitialFreshCounterValue *int
}

// Context mirrors trait viper.gobra.translator.context.Context.
type Context interface {
	// components
	Field() fields.Fields
	Array() arrays.Arrays
	SeqToSet() tos.SeqToSet
	SeqToMultiset() tos.SeqToMultiset
	SeqMultiplicity() multiplicity.SeqMultiplicity
	Option() options.Options
	OptionToSeq() tos.OptionToSeq
	Slice() slices.Slices
	Fixpoint() fixpoints.Fixpoint
	Tuple() tuples.Tuples
	Equality() equality.Equality
	Condition() conditions.Conditions
	UnknownValue() unknowns.UnknownValues

	// translator (Scala protected; exported for Go package access)
	TypeEncoding() combinators.TypeEncoding

	DefaultEncoding() combinators.DefaultEncoding

	Typ(x in.Type) vpr.Type
	Variable(x in.BodyVar) *vpr.LocalVarDecl
	Member(x in.Member) util.MemberWriter[[]vpr.Member]
	Method(x in.Member) util.MemberWriter[*vpr.Method]
	Function(x in.Member) util.MemberWriter[*vpr.Function]
	Predicate(x in.Member) util.MemberWriter[*vpr.Predicate]
	GlobalVarDeclaration(x in.Member) util.MemberWriter[[]*vpr.Function]
	VarPrecondition(x *in.ParameterIn) (util.MemberWriter[vpr.Exp], bool)
	VarPostcondition(x *in.ParameterOut) (util.MemberWriter[vpr.Exp], bool)
	Initialization(x in.Location) util.CodeWriter[vpr.Stmt]
	Allocation(x in.Location) util.CodeWriter[vpr.Stmt]
	Assignment(x in.Assignee, rhs in.Expr, src in.Node) util.CodeWriter[vpr.Stmt]
	Equal(lhs, rhs in.Expr, src in.Node) util.CodeWriter[vpr.Exp]
	GoEqual(lhs, rhs in.Expr, src in.Node) util.CodeWriter[vpr.Exp]
	Low(e in.Expr, src in.Node) util.CodeWriter[vpr.Exp]
	Expression(x in.Expr) util.CodeWriter[vpr.Exp]
	TriggerExpr(x in.TriggerExpr) util.CodeWriter[vpr.Exp]
	Assertion(x in.Assertion) util.CodeWriter[vpr.Exp]
	Invariant(x in.Assertion) (util.CodeWriter[struct{}], vpr.Exp)
	Precondition(x in.Assertion) util.MemberWriter[vpr.Exp]
	Postcondition(x in.Assertion) util.MemberWriter[vpr.Exp]
	Reference(x in.Location) util.CodeWriter[vpr.Exp]
	Value(x in.Expr) util.CodeWriter[vpr.Exp]
	Footprint(x in.Location, perm in.Expr) util.CodeWriter[vpr.Exp]
	IsComparable(x in.Expr) util.Either[bool, util.CodeWriter[vpr.Exp]]
	Statement(x in.Stmt) util.CodeWriter[vpr.Stmt]

	// lookup
	Table() in.LookupTable
	LookupDefinedT(t *in.DefinedT) in.Type
	LookupFunction(f *in.FunctionProxy) in.FunctionMember
	LookupMethod(m *in.MethodProxy) in.MethodMember
	LookupMPredicate(p *in.MPredicateProxy) *in.MPredicate
	LookupFPredicate(p *in.FPredicateProxy) *in.FPredicate
	UnderlyingType(t in.Type) in.Type

	// mapping
	AddVars(vars ...*vpr.LocalVarDecl) Context

	// fresh variable counter: public iterator and internal iterator with counter access
	FreshNames() FreshNameIterator
	InternalFreshNames() FreshNameIterator

	// copy constructor (Scala `:=`)
	Copy(opts ContextOptions) Context
}

// FinalizeContext mirrors the concrete Scala method Context.finalize(col): it finalizes every
// component and the type encoding on the collector, in the same order as the Scala source.
func FinalizeContext(c Context, col Collector) {
	// components
	col.Finalize(c.Field())
	col.Finalize(c.Array())
	col.Finalize(c.SeqToSet())
	col.Finalize(c.SeqToMultiset())
	col.Finalize(c.SeqMultiplicity())
	col.Finalize(c.Option())
	col.Finalize(c.OptionToSeq())
	col.Finalize(c.Slice())
	col.Finalize(c.Fixpoint())
	col.Finalize(c.Tuple())
	col.Finalize(c.Equality())
	col.Finalize(c.Condition())
	col.Finalize(c.UnknownValue())

	// translators
	col.Finalize(c.TypeEncoding())
}
