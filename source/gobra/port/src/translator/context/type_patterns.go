// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/util/TypePatterns.scala.
//
// Dependencies bound to ported packages:
//   - gobra-direct/ast/ast_internal                 (Scala viper.gobra.ast.{internal => in})
//   - gobra-direct/ast/ast_internal/theory          (Scala viper.gobra.ast.internal.theory.TypeHead.isZeroSize)
//   - gobra-direct/theory                       (Scala viper.gobra.theory.Addressability)
//   - gobra-direct/translator/context           (Scala viper.gobra.translator.Context)
//
// Translation notes (behaviour preserved):
//   - Scala extractor objects (`::`, `/`, Sh, Ex, and the Context-scoped Ref, Bool, ..., ZeroSize)
//     cannot be expressed in Go. Each becomes a function that returns the extracted value(s) and an ok flag,
//     or a bool for the nullary patterns. Pattern arguments are taken in the same order as in Scala.
//   - Scala `ctx.X` implicit-class patterns take the context as an explicit first argument.
//   - Scala `case ctx.*(t) / Exclusive` is an infix pattern: the first sub-pattern matches the
//     type itself and the second matches its addressability. MatchRef translates it that way.
//   - Scala `== in.VoidT` is reference comparison with the singleton, so in.VoidTSingleton is compared.
//   - Scala `Option[T]` results become (T, bool). Scala `Vector[T]` becomes []T.
//   - Scala `underlyingType` is @tailrec; the Go loop is equivalent.
//   - Context is the first argument of every function that needs it, matching Scala's (typ)(ctx) order
//     with the context moved first for Go.
package context

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	itheory "gobra-direct/ast/ast_internal/theory"
	"gobra-direct/theory"
)

// MatchTyped is Scala object `::`: it splits an expression into the expression and its type.
func MatchTyped(arg in.Expr) (in.Expr, in.Type) {
	return arg, arg.GetTyp()
}

// MatchAddressability is Scala object `/`: it splits a type into the type and its addressability modifier.
func MatchAddressability(arg in.Type) (in.Type, theory.Addressability) {
	return arg, arg.GetAddressability()
}

// MatchSh is Scala object Sh: whether the type is shared.
func MatchSh(arg in.Type) bool {
	return arg.GetAddressability().IsShared()
}

// MatchEx is Scala object Ex: whether the type is exclusive.
func MatchEx(arg in.Type) bool {
	return arg.GetAddressability().IsExclusive()
}

// MatchRef is Scala pattern Ref. It returns T for exclusive *T and for shared T,
// both of which have the same memory layout used to encode the address of a type.
func MatchRef(ctx Context, arg in.Type) (in.Type, bool) {
	// The outer / extractor reads the addressability before the nested * pattern.
	base, addr := MatchAddressability(arg)
	if t, ok := MatchStar(ctx, base); ok && addr == theory.Exclusive {
		return t, true
	}
	if MatchSh(arg) {
		return arg, true
	}
	return nil, false
}

// MatchBool is Scala pattern Bool.
func MatchBool(ctx Context, arg in.Type) bool {
	_, ok := UnderlyingType(ctx, arg).(*in.BoolT)
	return ok
}

// MatchString is Scala pattern String.
func MatchString(ctx Context, arg in.Type) bool {
	_, ok := UnderlyingType(ctx, arg).(*in.StringT)
	return ok
}

// MatchFloat32 is Scala pattern Float32.
func MatchFloat32(ctx Context, arg in.Type) bool {
	_, ok := UnderlyingType(ctx, arg).(*in.Float32T)
	return ok
}

// MatchFloat64 is Scala pattern Float64.
func MatchFloat64(ctx Context, arg in.Type) bool {
	_, ok := UnderlyingType(ctx, arg).(*in.Float64T)
	return ok
}

// MatchInt is Scala pattern Int.
func MatchInt(ctx Context, arg in.Type) bool {
	_, ok := UnderlyingType(ctx, arg).(*in.IntT)
	return ok
}

// MatchVoid is Scala pattern Void: reference comparison with the in.VoidT singleton.
func MatchVoid(ctx Context, arg in.Type) bool {
	return UnderlyingType(ctx, arg) == in.Type(in.VoidTSingleton)
}

// MatchFunction is Scala pattern Function.
func MatchFunction(ctx Context, arg in.Type) (*in.FunctionT, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.FunctionT)
	return t, ok
}

// MatchPerm is Scala pattern Perm.
func MatchPerm(ctx Context, arg in.Type) bool {
	_, ok := UnderlyingType(ctx, arg).(*in.PermissionT)
	return ok
}

// MatchArray is Scala pattern Array: returns (length, element type).
func MatchArray(ctx Context, arg in.Type) (*big.Int, in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.ArrayT)
	if !ok {
		return nil, nil, false
	}
	return t.Length, t.Elems, true
}

// MatchSlice is Scala pattern Slice: returns the element type.
func MatchSlice(ctx Context, arg in.Type) (in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.SliceT)
	if !ok {
		return nil, false
	}
	return t.Elems, true
}

// MatchMap is Scala pattern Map: returns (keys, values).
func MatchMap(ctx Context, arg in.Type) (in.Type, in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.MapT)
	if !ok {
		return nil, nil, false
	}
	return t.Keys, t.Values, true
}

// MatchSeq is Scala pattern Seq: returns the element type.
func MatchSeq(ctx Context, arg in.Type) (in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.SequenceT)
	if !ok {
		return nil, false
	}
	return t.T, true
}

// MatchSet is Scala pattern Set: returns the element type.
func MatchSet(ctx Context, arg in.Type) (in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.SetT)
	if !ok {
		return nil, false
	}
	return t.T, true
}

// MatchMultiset is Scala pattern Multiset: returns the element type.
func MatchMultiset(ctx Context, arg in.Type) (in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.MultisetT)
	if !ok {
		return nil, false
	}
	return t.T, true
}

// MatchMathematicalMap is Scala pattern MathematicalMap: returns (keys, values).
func MatchMathematicalMap(ctx Context, arg in.Type) (in.Type, in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.MathMapT)
	if !ok {
		return nil, nil, false
	}
	return t.Keys, t.Values, true
}

// MatchAnySet is Scala pattern AnySet: returns the element type of a multiset or set.
func MatchAnySet(ctx Context, arg in.Type) (in.Type, bool) {
	switch t := UnderlyingType(ctx, arg).(type) {
	case *in.MultisetT:
		return t.T, true
	case *in.SetT:
		return t.T, true
	default:
		return nil, false
	}
}

// MatchOption is Scala pattern Option: returns the element type.
func MatchOption(ctx Context, arg in.Type) (in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.OptionT)
	if !ok {
		return nil, false
	}
	return t.T, true
}

// MatchAdt is Scala pattern Adt.
func MatchAdt(ctx Context, arg in.Type) (*in.AdtT, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.AdtT)
	return t, ok
}

// MatchAdtClause is Scala pattern AdtClause.
func MatchAdtClause(ctx Context, arg in.Type) (*in.AdtClauseT, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.AdtClauseT)
	return t, ok
}

// MatchPointer is Scala pattern Pointer: returns the pointed-to type.
func MatchPointer(ctx Context, arg in.Type) (in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.PointerT)
	if !ok {
		return nil, false
	}
	return t.T, true
}

// MatchStar is Scala pattern `*` (an alias of Pointer for pointer types).
func MatchStar(ctx Context, arg in.Type) (in.Type, bool) {
	return MatchPointer(ctx, arg)
}

// MatchStruct is Scala pattern Struct: returns the fields.
func MatchStruct(ctx Context, arg in.Type) ([]*in.Field, bool) {
    fields,ok:=MatchRetainedStructFields(ctx,arg)
    if !ok{return nil,false}
    return fields.Values(),true
}

// Actual Struct extractor retains the original Vector; the legacy
// read-only slice view above is not a new source occurrence.
func MatchRetainedStructFields(ctx Context,arg in.Type)(in.SourceStructFieldsVector,bool){
    t,ok:=UnderlyingType(ctx,arg).(*in.StructT)
    if !ok{return in.SourceStructFieldsVector{},false}
    return t.Fields,true
}

// MatchInterface is Scala pattern Interface: returns the interface name.
func MatchInterface(ctx Context, arg in.Type) (string, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.InterfaceT)
	if !ok {
		return "", false
	}
	return t.Name, true
}

// MatchNotInterface is Scala pattern NotInterface: whether the underlying type is not an interface.
func MatchNotInterface(ctx Context, arg in.Type) bool {
	_, isInterface := UnderlyingType(ctx, arg).(*in.InterfaceT)
	return !isInterface
}

// MatchDomain is Scala pattern Domain.
func MatchDomain(ctx Context, arg in.Type) (*in.DomainT, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.DomainT)
	return t, ok
}

// MatchTuple is Scala pattern Tuple: returns the component types.
func MatchTuple(ctx Context, arg in.Type) ([]in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.TupleT)
	if !ok {
		return nil, false
	}
	return t.Ts, true
}

// MatchChannel is Scala pattern Channel: returns the element type.
func MatchChannel(ctx Context, arg in.Type) (in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.ChannelT)
	if !ok {
		return nil, false
	}
	return t.Elem, true
}

// MatchPred is Scala pattern Pred: returns the argument types.
func MatchPred(ctx Context, arg in.Type) ([]in.Type, bool) {
	t, ok := UnderlyingType(ctx, arg).(*in.PredT)
	if !ok {
		return nil, false
	}
	return t.Args, true
}

// MatchZeroSize is Scala pattern ZeroSize: whether the underlying type has zero size.
func MatchZeroSize(ctx Context, arg in.Type) bool {
	typ := UnderlyingType(ctx, arg)
	tbl := ctx.Table()
	return itheory.IsZeroSize(typ, &tbl)
}

// UnderlyingType returns the underlying type of the argument type.
// Scala: @tailrec def underlyingType(typ)(ctx).
func UnderlyingType(ctx Context, typ in.Type) in.Type {
	for {
		t, ok := typ.(*in.DefinedT)
		if !ok {
			return typ
		}
		typ = ctx.LookupDefinedT(t)
	}
}

// StructType returns the underlying struct type of the argument, or false if it is not a struct type.
func StructType(ctx Context, typ in.Type) (*in.StructT, bool) {
	t, ok := UnderlyingType(ctx, typ).(*in.StructT)
	return t, ok
}

// PointerTyp returns the underlying pointer's element type of the argument, or false if it is not a pointer type.
func PointerTyp(ctx Context, typ in.Type) (in.Type, bool) {
	t, ok := UnderlyingType(ctx, typ).(*in.PointerT)
	if !ok {
		return nil, false
	}
	return t.T, true
}

// ArrayType returns the underlying array type of the argument, or false if it is not an array type.
func ArrayType(ctx Context, typ in.Type) (*in.ArrayT, bool) {
	t, ok := UnderlyingType(ctx, typ).(*in.ArrayT)
	return t, ok
}
