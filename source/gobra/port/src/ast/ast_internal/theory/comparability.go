// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/ast/internal/theory/Comparability.scala.
//
// Provisional dependencies (unported or not yet bound, not stubbed):
//   - gobra-direct/ast/ast_internal   (Scala viper.gobra.ast.internal._, `in`)
//   - gobra-direct/theory         (Scala viper.gobra.theory.Addressability, `addr`)
//   - gobra-direct/util           (Scala viper.gobra.util.RoseTree)
//   - TypeHead / typeHead / TypeTree come from type_head.go in this package.
package theory

import (
	in "gobra-direct/ast/ast_internal"
	addr "gobra-direct/theory"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// Kind is the supertype of the different kinds of comparability (sealed in Scala).
type Kind int

const (
	// KindComparable: types that are always comparable.
	KindComparable Kind = iota
	// KindNonComparable: types that are never comparable.
	KindNonComparable
	// KindDynamic: types that are comparable depending on their dynamic value.
	KindDynamic
	// KindRecursive: types that are comparable when their element types are comparable.
	KindRecursive
)

// CompareKind returns the kind of comparability for the argument type head.
// reg resolves a defined type to its underlying type (Scala `reg: DefinedT => Type`).
// Scala @tailrec is expressed as an explicit loop over the head.
func CompareKind(typeHead TypeHead, reg func(*in.DefinedT) in.Type) Kind {
	for {
		switch hd := typeHead.(type) {
		case *BoolHD, *StringHD, *IntHD, *Float32HD, *Float64HD, *PointerHD:
			return KindComparable
		case *DefinedHD:
			typeHead = typeHeadOf(reg(in.NewDefinedT(hd.Name,addr.Exclusive)))
		case *StructHD, *ArrayHD, *SeqHD, *SetHD, *MSetHD, *MathMapHD, *OptionHD, *TupleHD:
			return KindRecursive
		case *FunctionHD, *SliceHD, *MapHD, *ChannelHD:
			return KindNonComparable
		case *InterfaceHD:
			return KindDynamic
		case *DomainHD, *NilHD, *UnitHD, *PermHD, *SortHD, *AdtHD, *AdtClauseHD, *PredHD:
			return KindComparable
		default:
			panic(rt.NewMatchError(typeHead))
		}
	}
}

// typeHeadOf is the Go binding of Scala TypeHead.typeHead(typ) applied to an already-resolved type.
func typeHeadOf(typ in.Type) TypeHead {
	return typeHead(typ)
}

// Comparable returns whether the type tree is comparable. The second result is false when
// comparability depends on the dynamic value (Scala None).
func Comparable(typeTree util.RoseTree[TypeHead], reg func(*in.DefinedT) in.Type) (value bool, defined bool) {
	switch CompareKind(typeTree.Head, reg) {
	case KindComparable:
		return true, true
	case KindNonComparable:
		return false, true
	case KindDynamic:
		return false, false
	}
	// KindRecursive: combine the children, dropping undefined results (Scala flatMap over Option).
	children := typeTree.Children()
	var defined_ []bool
	for _, c := range children {
		if v, ok := Comparable(c, reg); ok {
			defined_ = append(defined_, v)
		}
	}
	for _, v := range defined_ {
		if !v {
			return false, true
		}
	}
	if len(defined_) == len(children) {
		return true, true
	}
	return false, false
}

// ComparableType returns whether the type is comparable. The second result is false when
// comparability depends on the dynamic value (Scala None).
func ComparableType(typ in.Type, reg func(*in.DefinedT) in.Type) (value bool, defined bool) {
	return Comparable(TypeTree(typ), reg)
}
