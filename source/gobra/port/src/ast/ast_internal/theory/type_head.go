// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/ast/internal/theory/TypeHead.scala.
//
// Provisional dependencies (unported or not yet bound, not stubbed):
//   - gobra-direct/ast/ast_internal   (Scala viper.gobra.ast.internal._, `in`)
//   - gobra-direct/theory         (Scala viper.gobra.theory.Addressability, `addr`)
//   - gobra-direct/util           (Scala viper.gobra.util.RoseTree, IntegerKind)
//   - Names.emptyInterface        (Scala viper.gobra.translator.Names, Names.scala:124).
//                                 Not imported from translator to avoid an import cycle; bound
//                                 here as EmptyInterfaceName, to be replaced by the Names port.
//   - LookupTable.LookupType is Scala ctx.lookup(DefinedT) (lookup_table.go:90; same definedTypes lookup).
package theory

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	addr "gobra-direct/theory"
	"gobra-direct/util"
)

// EmptyInterfaceName is the provisional binding of Names.emptyInterface ("empty_interface").
const EmptyInterfaceName = "empty_interface"

// TypeHead is the head of a type, used to abstract over types. Sealed in Scala.
type TypeHead interface{ isTypeHead() }

type typeHeadMarker struct{}

func (typeHeadMarker) isTypeHead() {}

// Case objects (Scala `case object`) are modelled as empty structs with pointer singletons.
type (
	BoolHD    struct{ typeHeadMarker }
	StringHD  struct{ typeHeadMarker }
	Float32HD struct{ typeHeadMarker }
	Float64HD struct{ typeHeadMarker }
	PointerHD struct{ typeHeadMarker }
	SliceHD   struct{ typeHeadMarker }
	MapHD     struct{ typeHeadMarker }
	ChannelHD struct{ typeHeadMarker }
	NilHD     struct{ typeHeadMarker }
	UnitHD    struct{ typeHeadMarker }
	PermHD    struct{ typeHeadMarker }
	SortHD    struct{ typeHeadMarker }
	SeqHD     struct{ typeHeadMarker }
	SetHD     struct{ typeHeadMarker }
	MSetHD    struct{ typeHeadMarker }
	MathMapHD struct{ typeHeadMarker }
	OptionHD  struct{ typeHeadMarker }
)

var (
	BoolHDSingleton    = &BoolHD{}
	StringHDSingleton  = &StringHD{}
	Float32HDSingleton = &Float32HD{}
	Float64HDSingleton = &Float64HD{}
	PointerHDSingleton = &PointerHD{}
	SliceHDSingleton   = &SliceHD{}
	MapHDSingleton     = &MapHD{}
	ChannelHDSingleton = &ChannelHD{}
	NilHDSingleton     = &NilHD{}
	UnitHDSingleton    = &UnitHD{}
	PermHDSingleton    = &PermHD{}
	SortHDSingleton    = &SortHD{}
	SeqHDSingleton     = &SeqHD{}
	SetHDSingleton     = &SetHD{}
	MSetHDSingleton    = &MSetHD{}
	MathMapHDSingleton = &MathMapHD{}
	OptionHDSingleton  = &OptionHD{}
)

// IntHD is the head of an integer type of the given kind.
type IntHD struct {
	typeHeadMarker
	Kind util.IntegerKind
}

// DefinedHD is the head of a defined type.
type DefinedHD struct {
	typeHeadMarker
	Name string
}

// FunctionHD is the head of a function type with the given arity.
type FunctionHD struct {
	typeHeadMarker
	Arity int
}

// StructField holds, for each field, the name and whether the field is ghost.
type StructField struct {
	Name  string
	Ghost bool
}

// StructHD is the head of a struct type. Fields store name and ghost flag per field.
type StructHD struct {
	typeHeadMarker
	Fields []StructField
}

// ArrayHD is the head of an array type of the given size.
type ArrayHD struct {
	typeHeadMarker
	Size *big.Int
}

// InterfaceHD is the head of an interface type.
type InterfaceHD struct {
	typeHeadMarker
	Name string
}

// DomainHD is the head of a domain type.
type DomainHD struct {
	typeHeadMarker
	Name string
}

// TupleHD is the head of a tuple type with the given arity.
type TupleHD struct {
	typeHeadMarker
	Arity int
}

// AdtHD is the head of an ADT type.
type AdtHD struct {
	typeHeadMarker
	Name string
}

// AdtClauseHD is the head of an ADT clause type.
type AdtClauseHD struct {
	typeHeadMarker
	Name string
}

// PredHD is the head of a predicate type with the given arity.
type PredHD struct {
	typeHeadMarker
	Arity int
}

// EmptyInterfaceHD is the head of the empty interface (Scala `val emptyInterfaceHD`).
var EmptyInterfaceHD = &InterfaceHD{Name: EmptyInterfaceName}

// TypeTree returns a tree representation of the type.
func TypeTree(typ in.Type) util.RoseTree[TypeHead] {
	return roseTreeOf(typeHead(typ), children(typ), TypeTree)
}

// roseTreeOf builds a RoseTree from a head and the trees of its children (Scala RoseTree(head, children map f)).
func roseTreeOf[H any](head H, kids []in.Type, f func(in.Type) util.RoseTree[H]) util.RoseTree[H] {
	sub := make([]util.RoseTree[H], len(kids))
	for i, k := range kids {
		sub[i] = f(k)
	}
	return util.NewRoseTree(head, sub...)
}

// TypeHeadWithAddressability pairs a type head with its addressability (Scala tuple (TypeHead, Addressability)).
type TypeHeadWithAddressability struct {
	Head           TypeHead
	Addressability addr.Addressability
}

// TypeTreeWithAddressability returns a tree representation of the type where the
// addressability information is preserved.
func TypeTreeWithAddressability(typ in.Type) util.RoseTree[TypeHeadWithAddressability] {
	return roseTreeOf(TypeHeadWithAddressability{Head: typeHead(typ), Addressability: typ.GetAddressability()}, children(typ), TypeTreeWithAddressability)
}

// TypeHeadOf is TypeHead.typeHead(Type), exposed for callers translating one type at a time.
func TypeHeadOf(typ in.Type) TypeHead { return typeHead(typ) }

// ChildrenOfType is TypeHead.children(Type), without recursively materializing a type tree.
func ChildrenOfType(typ in.Type) []in.Type { return children(typ) }

// typeHead returns the type-head representation of the argument type.
func typeHead(typ in.Type) TypeHead {
	switch t := typ.(type) {
	case *in.BoolT:
		return BoolHDSingleton
	case *in.StringT:
		return StringHDSingleton
	case *in.IntT:
		return &IntHD{Kind: t.Kind}
	case *in.Float32T:
		return Float32HDSingleton
	case *in.Float64T:
		return Float64HDSingleton
	case *in.PointerT:
		return PointerHDSingleton
	case *in.DefinedT:
		return &DefinedHD{Name: t.Name}
	case *in.FunctionT:
		return &FunctionHD{Arity: len(t.Args)}
	case *in.StructT:
		fields := make([]StructField, t.Fields.Len())
		for i, f := range t.Fields.Values() {
			fields[i] = StructField{Name: f.Name, Ghost: f.Ghost}
		}
		return &StructHD{Fields: fields}
	case *in.InterfaceT:
		return &InterfaceHD{Name: t.Name}
	case *in.DomainT:
		return &DomainHD{Name: t.Name}
	case *in.ChannelT:
		return ChannelHDSingleton
	case *in.VoidT:
		return UnitHDSingleton
	case *in.PermissionT:
		return PermHDSingleton
	case *in.SortT:
		return SortHDSingleton
	case *in.ArrayT:
		return &ArrayHD{Size: t.Length}
	case *in.SliceT:
		return SliceHDSingleton
	case *in.MapT:
		return MapHDSingleton
	case *in.SequenceT:
		return SeqHDSingleton
	case *in.SetT:
		return SetHDSingleton
	case *in.MultisetT:
		return MSetHDSingleton
	case *in.MathMapT:
		return MathMapHDSingleton
	case *in.OptionT:
		return OptionHDSingleton
	case *in.TupleT:
		return &TupleHD{Arity: len(t.Ts)}
	case *in.AdtT:
		return &AdtHD{Name: t.Name}
	case *in.AdtClauseT:
		return &AdtClauseHD{Name: t.Name}
	case *in.PredT:
		return &PredHD{Arity: len(t.Args)}
	}
	panic("typeHead: unhandled type")
}

// children returns the direct children types of a type.
func children(typ in.Type) []in.Type {
	switch t := typ.(type) {
	case *in.BoolT, *in.StringT, *in.IntT, *in.Float32T, *in.Float64T:
		return nil
	case *in.PointerT:
		return []in.Type{t.T}
	case *in.DefinedT:
		return nil
	case *in.FunctionT:
		return append(append([]in.Type{}, t.Args...), t.Res...)
	case *in.StructT:
		out := make([]in.Type, t.Fields.Len())
		for i, f := range t.Fields.Values() {
			out[i] = f.Typ
		}
		return out
	case *in.InterfaceT, *in.DomainT, *in.VoidT, *in.PermissionT, *in.SortT:
		return nil
	case *in.ChannelT:
		return []in.Type{t.Elem}
	case *in.ArrayT:
		return []in.Type{t.Elems}
	case *in.SliceT:
		return []in.Type{t.Elems}
	case *in.MapT:
		return []in.Type{t.Keys, t.Values}
	case *in.SequenceT:
		return []in.Type{t.T}
	case *in.SetT:
		return []in.Type{t.T}
	case *in.MultisetT:
		return []in.Type{t.T}
	case *in.MathMapT:
		return []in.Type{t.Keys, t.Values}
	case *in.OptionT:
		return []in.Type{t.T}
	case *in.TupleT:
		return t.Ts
	case *in.AdtT, *in.AdtClauseT:
		return nil
	case *in.PredT:
		return t.Args
	}
	panic("children: unhandled type")
}

// ChildrenExpr returns the direct children expressions of a type expression.
func ChildrenExpr(typ in.TypeExpr) []in.Expr {
	switch t := typ.(type) {
	case *in.BoolTExpr, *in.StringTExpr, *in.IntTExpr, *in.Float32TExpr, *in.Float64TExpr:
		return nil
	case *in.PointerTExpr:
		return []in.Expr{t.Elems}
	case *in.DefinedTExpr:
		return nil
	case *in.StructTExpr:
		out := make([]in.Expr, len(t.Fields))
		for i, f := range t.Fields {
			out[i] = f.F1
		}
		return out
	case *in.ArrayTExpr:
		return []in.Expr{t.Elems}
	case *in.SliceTExpr:
		return []in.Expr{t.Elems}
	case *in.MapTExpr:
		return []in.Expr{t.Keys, t.Elems}
	case *in.PermTExpr:
		return nil
	case *in.SequenceTExpr:
		return []in.Expr{t.Elems}
	case *in.SetTExpr:
		return []in.Expr{t.Elems}
	case *in.MultisetTExpr:
		return []in.Expr{t.Elems}
	case *in.MathMapTExpr:
		return []in.Expr{t.Keys, t.Elems}
	case *in.OptionTExpr:
		return []in.Expr{t.Elems}
	case *in.TupleTExpr:
		return t.Elems
	}
	panic("ChildrenExpr: unhandled type expression")
}

// TypeHeadOfExpr returns the type-head representation of the argument type expression.
func TypeHeadOfExpr(typ in.TypeExpr) TypeHead {
	switch t := typ.(type) {
	case *in.BoolTExpr:
		return BoolHDSingleton
	case *in.StringTExpr:
		return StringHDSingleton
	case *in.IntTExpr:
		return &IntHD{Kind: t.Kind}
	case *in.Float32TExpr:
		return Float32HDSingleton
	case *in.Float64TExpr:
		return Float64HDSingleton
	case *in.PointerTExpr:
		return PointerHDSingleton
	case *in.DefinedTExpr:
		return &DefinedHD{Name: t.Name}
	case *in.StructTExpr:
		fields := make([]StructField, len(t.Fields))
		for i, f := range t.Fields {
			fields[i] = StructField{Name: f.F0, Ghost: f.F2}
		}
		return &StructHD{Fields: fields}
	case *in.ArrayTExpr:
		return &ArrayHD{Size: t.Length}
	case *in.SliceTExpr:
		return SliceHDSingleton
	case *in.MapTExpr:
		return MapHDSingleton
	case *in.PermTExpr:
		return PermHDSingleton
	case *in.SequenceTExpr:
		return SeqHDSingleton
	case *in.SetTExpr:
		return SetHDSingleton
	case *in.MultisetTExpr:
		return MSetHDSingleton
	case *in.MathMapTExpr:
		return MathMapHDSingleton
	case *in.OptionTExpr:
		return OptionHDSingleton
	case *in.TupleTExpr:
		return &TupleHD{Arity: len(t.Elems)}
	}
	panic("TypeHeadOfExpr: unhandled type expression")
}

// Arity returns the arity of the type represented by the argument type head.
func Arity(typeHead TypeHead) int {
	switch t := typeHead.(type) {
	case *BoolHD, *StringHD, *IntHD, *Float32HD, *Float64HD, *DefinedHD, *InterfaceHD, *DomainHD,
		*UnitHD, *PermHD, *SortHD, *AdtHD, *AdtClauseHD, *NilHD:
		return 0
	case *PointerHD, *ArrayHD, *SliceHD, *ChannelHD, *SeqHD, *SetHD, *MSetHD, *OptionHD:
		return 1
	case *FunctionHD:
		return t.Arity
	case *StructHD:
		return len(t.Fields)
	case *MapHD, *MathMapHD:
		return 2
	case *TupleHD:
		return t.Arity
	case *PredHD:
		return t.Arity
	}
	panic("Arity: unhandled type head")
}

// IsZeroSize reports whether the type is of zero size. Looks up defined types via lookup.
func IsZeroSize(t in.Type, ctx *in.LookupTable) bool {
	return IsZeroSizeTree(TypeTree(t), ctx)
}

// IsZeroSizeTree is the RoseTree variant of IsZeroSize.
func IsZeroSizeTree(t util.RoseTree[TypeHead], ctx *in.LookupTable) bool {
	switch hd := t.Head.(type) {
	case *StructHD:
		for _, c := range t.Children() {
			if !IsZeroSizeTree(c, ctx) {
				return false
			}
		}
		return true
	case *ArrayHD:
		if hd.Size.Sign() == 0 {
			return true
		}
		for _, c := range t.Children() {
			if !IsZeroSizeTree(c, ctx) {
				return false
			}
		}
		return true
	case *DefinedHD:
		return IsZeroSize(ctx.LookupType(in.NewDefinedT(hd.Name,addr.Exclusive)), ctx)
	default:
		return false
	}
}
