// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/context/ContextImpl.scala.
//
// Scala `case class ContextImpl` plus the concrete delegating methods that the Scala trait
// Context defines with bodies (typ, variable, lookup, underlyingType, ...). Go places those
// bodies on this implementing type, since interfaces cannot carry them.
//
// Dependencies (all present under port/src except viper/rt, an external module):
//   - gobra-direct/ast/ast_internal           (Scala LookupTable, BuiltInFunction/Method/MPredicate/FPredicate
//     and FunctionMember/MethodMember/MPredicate/FPredicate; `in`)
//   - gobra-direct/translator/names       (Scala viper.gobra.translator.Names.freshNamePrefix)
//   - gobra-direct/translator/util        (Scala ViperWriter; MustApply for Scala total application of a
//     partial encoding `enc(this)(x)`; Either)
//   - gobra-direct/translator/encodings/combinators, gobra-direct/translator/library/*,
//     gobra-direct/viper/silver           (as in context.go)
//
// Interface assumptions (recorded, not stubbed):
//   - TypeEncoding methods are curried in Scala as enc(this)(x); in Go they are modelled as
//     TypeEncoding.X(ctx) returning a PartialFunc, applied through util.MustApply. Scala's MatchError
//     on an undefined input is therefore a violation panic in util.MustApply. Typ alone returns a
//     util.PartialFunction, whose own Apply raises the source error.
//   - Scala `copy(...)` with a default `initialFreshCounterValueN = internalFreshNames.getValue` takes
//     the current counter when the option is not supplied.
//   - Scala `addVars(vars*)` returns `this`, reproduced exactly.
package context

import (
	"strconv"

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
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// ContextImpl mirrors case class viper.gobra.translator.context.ContextImpl.
type ContextImpl struct {
	field           fields.Fields
	array           arrays.Arrays
	seqToSet        tos.SeqToSet
	seqToMultiset   tos.SeqToMultiset
	seqMultiplicity multiplicity.SeqMultiplicity
	option          options.Options
	optionToSeq     tos.OptionToSeq
	slice           slices.Slices
	fixpoint        fixpoints.Fixpoint
	tuple           tuples.Tuples
	equality        equality.Equality
	condition       conditions.Conditions
	unknownValue    unknowns.UnknownValues
	typeEncoding    combinators.TypeEncoding
	defaultEncoding combinators.DefaultEncoding
	table           in.LookupTable
	initialFreshCounterValue int

	internalFreshNames *freshNameIteratorImpl
    sourceWriterOwner *combinators.FinalTypeEncoding
}

// NewContextImpl mirrors the Scala primary constructor with its default initialFreshCounterValue = 0.
func NewContextImpl(c ContextImpl) *ContextImpl {
    // Source constructor initialFreshCounterValue is Scala Int. Keep
    // the existing native int parameter as a projection, not a wider
    // counter domain or an implicit narrowing of an invalid input.
    initial:=int32(c.initialFreshCounterValue)
    if int(initial)!=c.initialFreshCounterValue{panic(in.ScopedLookupTableUnavailable{Stage:"source Context initial fresh counter Int"})}
    c.internalFreshNames=&freshNameIteratorImpl{initialValue:initial,currentValue:initial}
	return &c
}

// NewContextImplFromConfig mirrors the Scala auxiliary constructor this(conf, table).
func NewContextImplFromConfig(conf TranslatorConfig, table in.LookupTable) *ContextImpl {
	return NewContextImpl(ContextImpl{
		field:           conf.Field(),
		array:           conf.Array(),
		seqToSet:        conf.SeqToSet(),
		seqToMultiset:   conf.SeqToMultiset(),
		seqMultiplicity: conf.SeqMultiplicity(),
		option:          conf.Option(),
		optionToSeq:     conf.OptionToSeq(),
		slice:           conf.Slice(),
		fixpoint:        conf.Fixpoint(),
		tuple:           conf.Tuple(),
		equality:        conf.Equality(),
		condition:       conf.Condition(),
		unknownValue:    conf.UnknownValue(),
		typeEncoding:    conf.TypeEncoding(),
		defaultEncoding: conf.DefaultEncoding(),
		table:           table,
	})
}

// Source Writer provenance is installed by the actual scoped Program
// context construction, not inferred by checking a table or an arbitrary
// caller-provided framework component.
func NewScopedSourceContextImplFromConfig(conf TranslatorConfig, table in.LookupTable) *ContextImpl {
    c:=NewContextImplFromConfig(conf,table)
    owner,ok:=c.typeEncoding.(*combinators.FinalTypeEncoding)
    if !ok || !owner.ScopedSourceWriterOwner(){
        panic(in.ScopedLookupTableUnavailable{Stage:"source Writer Context final encoding"})
    }
    c.sourceWriterOwner=owner
    return c
}

func(c *ContextImpl) ScopedSourceWriterCausedBy() bool {
    if c.sourceWriterOwner==nil{return false}
    owner,ok:=c.typeEncoding.(*combinators.FinalTypeEncoding)
    if !ok || owner!=c.sourceWriterOwner || !owner.ScopedSourceWriterOwner(){
        panic(in.ScopedLookupTableUnavailable{Stage:"source Writer Context owner changed"})
    }
    return true
}

// freshNameIteratorImpl mirrors case class FreshNameIteratorImpl(private val initialValue: Int).
type freshNameIteratorImpl struct {
    initialValue int32
    currentValue int32
}

// HasNext always reports true, as in the Scala source.
func (f *freshNameIteratorImpl) HasNext() bool { return true }

// Next returns the next fresh name and advances the counter.
func (f *freshNameIteratorImpl) Next() (string, bool) {
	value := f.currentValue
	f.currentValue++
    // Scala currentValue += 1 wraps the signed Int independently of
    // native word size. Format the saved pre-increment value.
    return names.FreshNamePrefix+strconv.Itoa(int(value)),true
}

// GetValue returns the current counter value.
func (f *freshNameIteratorImpl) GetValue() int { return int(f.currentValue) }

// Field returns the field component.
func (c *ContextImpl) Field() fields.Fields { return c.field }

// Array returns the array component.
func (c *ContextImpl) Array() arrays.Arrays { return c.array }

// SeqToSet returns the sequence-to-set component.
func (c *ContextImpl) SeqToSet() tos.SeqToSet { return c.seqToSet }

// SeqToMultiset returns the sequence-to-multiset component.
func (c *ContextImpl) SeqToMultiset() tos.SeqToMultiset { return c.seqToMultiset }

// SeqMultiplicity returns the sequence multiplicity component.
func (c *ContextImpl) SeqMultiplicity() multiplicity.SeqMultiplicity { return c.seqMultiplicity }

// Option returns the option component.
func (c *ContextImpl) Option() options.Options { return c.option }

// OptionToSeq returns the option-to-sequence component.
func (c *ContextImpl) OptionToSeq() tos.OptionToSeq { return c.optionToSeq }

// Slice returns the slice component.
func (c *ContextImpl) Slice() slices.Slices { return c.slice }

// Fixpoint returns the fixpoint component.
func (c *ContextImpl) Fixpoint() fixpoints.Fixpoint { return c.fixpoint }

// Tuple returns the tuple component.
func (c *ContextImpl) Tuple() tuples.Tuples { return c.tuple }

// Equality returns the equality component.
func (c *ContextImpl) Equality() equality.Equality { return c.equality }

// Condition returns the condition component.
func (c *ContextImpl) Condition() conditions.Conditions { return c.condition }

// UnknownValue returns the unknown-value component.
func (c *ContextImpl) UnknownValue() unknowns.UnknownValues { return c.unknownValue }

// TypeEncoding returns the type encoding.
func (c *ContextImpl) TypeEncoding() combinators.TypeEncoding { return c.typeEncoding }

// DefaultEncoding returns the default encoding.
func (c *ContextImpl) DefaultEncoding() combinators.DefaultEncoding { return c.defaultEncoding }

// Table returns the lookup table.
func (c *ContextImpl) Table() in.LookupTable { return c.table }

// Typ mirrors def typ(x) = typeEncoding.typ(this)(x).
func (c *ContextImpl) Typ(x in.Type) vpr.Type {
	return c.typeEncoding.Typ(c).Apply(x)
}

// Variable mirrors def variable(x) = typeEncoding.variable(this)(x).
func (c *ContextImpl) Variable(x in.BodyVar) *vpr.LocalVarDecl {
	return c.typeEncoding.Variable(c).Apply(x)
}

// Member mirrors def member(x) = typeEncoding.member(this)(x).
func (c *ContextImpl) Member(x in.Member) util.MemberWriter[[]vpr.Member] {
	return util.MustApply(c.typeEncoding.Member(c), x)
}

// Method mirrors def method(x) = typeEncoding.finalMethod(this)(x).
func (c *ContextImpl) Method(x in.Member) util.MemberWriter[*vpr.Method] {
	return util.MustApply(c.typeEncoding.FinalMethod(c), x)
}

// Function mirrors def function(x) = typeEncoding.finalFunction(this)(x).
func (c *ContextImpl) Function(x in.Member) util.MemberWriter[*vpr.Function] {
	return util.MustApply(c.typeEncoding.FinalFunction(c), x)
}

// Predicate mirrors def predicate(x) = typeEncoding.finalPredicate(this)(x).
func (c *ContextImpl) Predicate(x in.Member) util.MemberWriter[*vpr.Predicate] {
	return util.MustApply(c.typeEncoding.FinalPredicate(c), x)
}

// GlobalVarDeclaration mirrors typeEncoding.finalGlobalVarDeclatarion(this)(x); the Scala spelling is kept.
func (c *ContextImpl) GlobalVarDeclaration(x in.Member) util.MemberWriter[[]*vpr.Function] {
	return util.MustApply(c.typeEncoding.FinalGlobalVarDeclatarion(c), x)
}

// VarPrecondition mirrors `def varPrecondition(x) = typeEncoding.varPrecondition(this).lift(x)`: the comma-ok
// application of the partial function is Scala's `lift`; it never throws (Context.scala:74).
func (c *ContextImpl) VarPrecondition(x *in.ParameterIn) (util.MemberWriter[vpr.Exp], bool) {
	return c.typeEncoding.VarPrecondition(c)(x)
}

// VarPostcondition mirrors `def varPostcondition(x) = typeEncoding.varPostcondition(this).lift(x)` (Context.scala:76).
func (c *ContextImpl) VarPostcondition(x *in.ParameterOut) (util.MemberWriter[vpr.Exp], bool) {
	return c.typeEncoding.VarPostcondition(c)(x)
}

// Initialization mirrors typeEncoding.initialization(this)(x).
func (c *ContextImpl) Initialization(x in.Location) util.CodeWriter[vpr.Stmt] {
	return util.MustApply(c.typeEncoding.Initialization(c), x)
}

// Allocation mirrors typeEncoding.allocate(this)(x).
func (c *ContextImpl) Allocation(x in.Location) util.CodeWriter[vpr.Stmt] {
	return util.MustApply(c.typeEncoding.Allocate(c), x)
}

// Assignment mirrors typeEncoding.assignment(this)(x, rhs, src).
func (c *ContextImpl) Assignment(x in.Assignee, rhs in.Expr, src in.Node) util.CodeWriter[vpr.Stmt] {
	return util.MustApply(c.typeEncoding.Assignment(c), rt.Tuple3[in.Assignee, in.Expr, in.Node]{F1: x, F2: rhs, F3: src})
}

// Equal mirrors typeEncoding.equal(this)(lhs, rhs, src).
func (c *ContextImpl) Equal(lhs, rhs in.Expr, src in.Node) util.CodeWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.Equal(c), rt.Tuple3[in.Expr, in.Expr, in.Node]{F1: lhs, F2: rhs, F3: src})
}

// GoEqual mirrors typeEncoding.goEqual(this)(lhs, rhs, src).
func (c *ContextImpl) GoEqual(lhs, rhs in.Expr, src in.Node) util.CodeWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.GoEqual(c), rt.Tuple3[in.Expr, in.Expr, in.Node]{F1: lhs, F2: rhs, F3: src})
}

// Low mirrors typeEncoding.low(this)(e, src).
func (c *ContextImpl) Low(e in.Expr, src in.Node) util.CodeWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.Low(c), rt.Tuple2[in.Expr, in.Node]{F1: e, F2: src})
}

// Expression mirrors typeEncoding.finalExpression(this)(x).
func (c *ContextImpl) Expression(x in.Expr) util.CodeWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.FinalExpression(c), x)
}

// TriggerExpr mirrors typeEncoding.triggerExpr(this)(x).
func (c *ContextImpl) TriggerExpr(x in.TriggerExpr) util.CodeWriter[vpr.Exp] {
	return c.typeEncoding.TriggerExpr(c).Apply(x)
}

// Assertion mirrors typeEncoding.finalAssertion(this)(x).
func (c *ContextImpl) Assertion(x in.Assertion) util.CodeWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.FinalAssertion(c), x)
}

// Invariant mirrors typeEncoding.invariant(this)(x), a pair of writer and expression.
func (c *ContextImpl) Invariant(x in.Assertion) (util.CodeWriter[struct{}], vpr.Exp) {
	p := util.MustApply(c.typeEncoding.Invariant(c), x)
	return p.First, p.Second
}

// Precondition mirrors typeEncoding.precondition(this)(x).
func (c *ContextImpl) Precondition(x in.Assertion) util.MemberWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.Precondition(c), x)
}

// Postcondition mirrors typeEncoding.postcondition(this)(x).
func (c *ContextImpl) Postcondition(x in.Assertion) util.MemberWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.Postcondition(c), x)
}

// Reference mirrors typeEncoding.reference(this)(x).
func (c *ContextImpl) Reference(x in.Location) util.CodeWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.Reference(c), x)
}

// Value mirrors typeEncoding.value(this)(x).
func (c *ContextImpl) Value(x in.Expr) util.CodeWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.Value(c), x)
}

// Footprint mirrors typeEncoding.addressFootprint(this)(x, perm).
func (c *ContextImpl) Footprint(x in.Location, perm in.Expr) util.CodeWriter[vpr.Exp] {
	return util.MustApply(c.typeEncoding.AddressFootprint(c), rt.Tuple2[in.Location, in.Expr]{F1: x, F2: perm})
}

// IsComparable mirrors typeEncoding.isComparable(this)(x), an Either[Boolean, CodeWriter].
func (c *ContextImpl) IsComparable(x in.Expr) util.Either[bool, util.CodeWriter[vpr.Exp]] {
	return util.MustApply(c.typeEncoding.IsComparable(c), x)
}

// Statement mirrors typeEncoding.finalStatement(this)(x).
func (c *ContextImpl) Statement(x in.Stmt) util.CodeWriter[vpr.Stmt] {
	return util.MustApply(c.typeEncoding.FinalStatement(c), x)
}

// LookupDefinedT mirrors lookup(t: in.DefinedT): in.Type = table.lookup(t).
func (c *ContextImpl) LookupDefinedT(t *in.DefinedT) in.Type {
	typ := c.table.LookupType(t)
	if typ == nil {
		panic(rt.NewNoSuchElementException("key not found: " + rt.Str(rt.T2(t.Name, t.GetAddressability()))))
	}
	return typ
}

// LookupFunction mirrors lookup(f: in.FunctionProxy); a built-in is translated by the type encoding.
func (c *ContextImpl) LookupFunction(f *in.FunctionProxy) in.FunctionMember {
	switch fm := c.table.LookupFunction(f).(type) {
	case in.FunctionMember:
		return fm
	case *in.BuiltInFunction:
		return util.MustApply(c.typeEncoding.BuiltInFunction(c), fm)
	case nil:
		panic(rt.NewNoSuchElementException("key not found: " + rt.Str(f)))
	default:
		panic(rt.NewMatchError(fm))
	}
}

// LookupMethod mirrors lookup(m: in.MethodProxy); a built-in is translated by the type encoding.
func (c *ContextImpl) LookupMethod(m *in.MethodProxy) in.MethodMember {
	switch mm := c.table.LookupMethod(m).(type) {
	case in.MethodMember:
		return mm
	case *in.BuiltInMethod:
		return util.MustApply(c.typeEncoding.BuiltInMethod(c), mm)
	case nil:
		panic(rt.NewNoSuchElementException("key not found: " + rt.Str(m)))
	default:
		panic(rt.NewMatchError(mm))
	}
}

// LookupMPredicate mirrors lookup(p: in.MPredicateProxy); a built-in is translated by the type encoding.
func (c *ContextImpl) LookupMPredicate(p *in.MPredicateProxy) *in.MPredicate {
	switch mp := c.table.LookupMPredicate(p).(type) {
	case *in.MPredicate:
		return mp
	case *in.BuiltInMPredicate:
		return util.MustApply(c.typeEncoding.BuiltInMPredicate(c), mp)
	case nil:
		panic(rt.NewNoSuchElementException("key not found: " + rt.Str(p)))
	default:
		panic(rt.NewMatchError(mp))
	}
}

// LookupFPredicate mirrors lookup(p: in.FPredicateProxy); a built-in is translated by the type encoding.
func (c *ContextImpl) LookupFPredicate(p *in.FPredicateProxy) *in.FPredicate {
	switch fp := c.table.LookupFPredicate(p).(type) {
	case *in.FPredicate:
		return fp
	case *in.BuiltInFPredicate:
		return util.MustApply(c.typeEncoding.BuiltInFPredicate(c), fp)
	case nil:
		panic(rt.NewNoSuchElementException("key not found: " + rt.Str(p)))
	default:
		panic(rt.NewMatchError(fp))
	}
}

// UnderlyingType mirrors the recursive Scala underlyingType.
func (c *ContextImpl) UnderlyingType(t in.Type) in.Type {
	if d, ok := t.(*in.DefinedT); ok {
		return c.UnderlyingType(c.LookupDefinedT(d))
	}
	return t
}

// AddVars mirrors override def addVars(vars*): Context = this.
func (c *ContextImpl) AddVars(vars ...*vpr.LocalVarDecl) Context { return c }

// FreshNames mirrors def freshNames: Iterator[String] = internalFreshNames.
func (c *ContextImpl) FreshNames() FreshNameIterator { return c.internalFreshNames }

// InternalFreshNames mirrors the val internalFreshNames.
func (c *ContextImpl) InternalFreshNames() FreshNameIterator { return c.internalFreshNames }

// Copy mirrors override def := (...) = copy(...). A nil option keeps the current value; the fresh
// counter defaults to the current counter value of this context, as in the Scala default argument.
func (c *ContextImpl) Copy(opts ContextOptions) Context {
	next := ContextImpl{
		field:           pick(opts.Field, c.field),
		array:           pick(opts.Array, c.array),
		seqToSet:        pick(opts.SeqToSet, c.seqToSet),
		seqToMultiset:   pick(opts.SeqToMultiset, c.seqToMultiset),
		seqMultiplicity: pick(opts.SeqMultiplicity, c.seqMultiplicity),
		option:          pick(opts.Option, c.option),
		optionToSeq:     pick(opts.OptionToSeq, c.optionToSeq),
		slice:           pick(opts.Slice, c.slice),
		fixpoint:        pick(opts.Fixpoint, c.fixpoint),
		tuple:           pick(opts.Tuple, c.tuple),
		equality:        pick(opts.Equality, c.equality),
		condition:       pick(opts.Condition, c.condition),
		unknownValue:    pick(opts.UnknownValue, c.unknownValue),
		typeEncoding:    pick(opts.TypeEncoding, c.typeEncoding),
		defaultEncoding: pick(opts.DefaultEncoding, c.defaultEncoding),
		table:           c.table,
	}
    if c.sourceWriterOwner!=nil{
        c.ScopedSourceWriterCausedBy()
        owner,ok:=next.typeEncoding.(*combinators.FinalTypeEncoding)
        if !ok || owner!=c.sourceWriterOwner{
            panic(in.ScopedLookupTableUnavailable{Stage:"source Writer Context copy encoding override"})
        }
        next.sourceWriterOwner=owner
    }
	if opts.InitialFreshCounterValue != nil {
		next.initialFreshCounterValue = *opts.InitialFreshCounterValue
	} else {
		next.initialFreshCounterValue = c.internalFreshNames.GetValue()
	}
	return NewContextImpl(next)
}

// pick returns the override when supplied, otherwise the current value. It stands in for the
// named default arguments of Scala's `:=` copy constructor (`xN: X = x`); every option field
// is an interface, so "not supplied" is exactly a nil interface.
func pick[T any](override T, current T) T {
	if any(override) == nil {
		return current
	}
	return override
}
