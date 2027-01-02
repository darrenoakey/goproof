// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/TypeBounds.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

import "math/big"

// TypeBounds defines the integer type bounds for one Gobra execution.
type TypeBounds struct {
	Int, Int8, Int16, Int32, Int64               IntegerKind
	UInt, UInt8, UInt16, UInt32, UInt64, UIntPtr IntegerKind
	UntypedConst, Byte, Rune                     IntegerKind
}

// NewTypeBounds is the Scala case-class constructor with its default arguments.
// Other argument selections can change individual fields on the returned value.
func NewTypeBounds() TypeBounds {
	return TypeBounds{
		Int: DefaultInt, Int8: SignedInteger8, Int16: SignedInteger16,
		Int32: SignedInteger32, Int64: SignedInteger64,
		UInt: DefaultUInt, UInt8: UnsignedInteger8, UInt16: UnsignedInteger16,
		UInt32: UnsignedInteger32, UInt64: UnsignedInteger64, UIntPtr: UIntPtr,
		UntypedConst: UnboundedInteger, Byte: Byte, Rune: Rune,
	}
}

// IntegerKind is the sealed Scala abstract case class with product field Name.
type IntegerKind interface {
	Name() string
	String() string
	isIntegerKind()
}

// BoundedIntegerKind is the sealed supertype of Signed and Unsigned.
type BoundedIntegerKind interface {
	IntegerKind
	NBits() int
	Upper() *big.Int
	Lower() *big.Int
}

type Signed interface {
	BoundedIntegerKind
	isSigned()
}

type Unsigned interface {
	BoundedIntegerKind
	isUnsigned()
}

type unboundedKind uint8

const UnboundedInteger unboundedKind = 0

func (unboundedKind) isIntegerKind()   {}
func (unboundedKind) Name() string     { return "integer" }
func (k unboundedKind) String() string { return integerKindString(k) }

type signedKind uint8

const (
	SignedInteger8 signedKind = iota
	SignedInteger16
	DefaultInt // Default 32-bit int.
	SignedInteger32
	Rune
	SignedInteger64
	IntWith64Bit
)

func (signedKind) isIntegerKind()   {}
func (signedKind) isSigned()        {}
func (k signedKind) String() string { return integerKindString(k) }

func (k signedKind) Name() string {
	switch k {
	case SignedInteger8:
		return "int8"
	case SignedInteger16:
		return "int16"
	case DefaultInt, IntWith64Bit:
		return "int"
	case SignedInteger32:
		return "int32"
	case Rune:
		return "rune"
	case SignedInteger64:
		return "int64"
	}
	Violation("unknown signed integer kind")
	return ""
}

func (k signedKind) NBits() int {
	switch k {
	case SignedInteger8:
		return 8
	case SignedInteger16:
		return 16
	case DefaultInt, SignedInteger32, Rune:
		return 32
	case SignedInteger64, IntWith64Bit:
		return 64
	}
	Violation("unknown signed integer kind")
	return 0
}

func (k signedKind) Upper() *big.Int {
	return new(big.Int).Sub(powerOfTwo(k.NBits()-1), big.NewInt(1))
}
func (k signedKind) Lower() *big.Int { return new(big.Int).Neg(powerOfTwo(k.NBits() - 1)) }

type unsignedKind uint8

const (
	Byte unsignedKind = iota
	UnsignedInteger8
	UnsignedInteger16
	UnsignedInteger32
	DefaultUInt // Default 32-bit uint.
	UnsignedInteger64
	UIntWith64Bit
	UIntPtr
)

func (unsignedKind) isIntegerKind()   {}
func (unsignedKind) isUnsigned()      {}
func (k unsignedKind) String() string { return integerKindString(k) }

func (k unsignedKind) Name() string {
	switch k {
	case Byte:
		return "byte"
	case UnsignedInteger8:
		return "uint8"
	case UnsignedInteger16:
		return "uint16"
	case UnsignedInteger32:
		return "uint32"
	case DefaultUInt, UIntWith64Bit:
		return "uint"
	case UnsignedInteger64:
		return "uint64"
	case UIntPtr:
		return "uintptr"
	}
	Violation("unknown unsigned integer kind")
	return ""
}

func (k unsignedKind) NBits() int {
	switch k {
	case Byte, UnsignedInteger8:
		return 8
	case UnsignedInteger16:
		return 16
	case UnsignedInteger32, DefaultUInt:
		return 32
	case UnsignedInteger64, UIntWith64Bit, UIntPtr:
		return 64
	}
	Violation("unknown unsigned integer kind")
	return 0
}

func (k unsignedKind) Upper() *big.Int {
	return new(big.Int).Sub(powerOfTwo(k.NBits()), big.NewInt(1))
}
func (unsignedKind) Lower() *big.Int { return big.NewInt(0) }

// Returning fresh integers preserves the externally immutable Scala BigInt
// values despite Go's math/big operations mutating their receivers.
func powerOfTwo(bits int) *big.Int { return new(big.Int).Lsh(big.NewInt(1), uint(bits)) }

func integerKindString(k IntegerKind) string { return "IntegerKind(" + k.Name() + ")" }

// EqualIntegerKinds models the inherited Scala IntegerKind case-class
// comparison on the single constructor member Name, not singleton identity.
func EqualIntegerKinds(left, right IntegerKind) bool {
	if left == right {
		return true
	}
	return left != nil && right != nil && left.Name() == right.Name()
}

// MergeIntegerKinds translates TypeBounds.merge, in the same match order.
func MergeIntegerKinds(integerKind1, integerKind2 IntegerKind) IntegerKind {
	switch {
	case EqualIntegerKinds(integerKind1, integerKind2):
		return integerKind1
	case integerKind2 == UnboundedInteger:
		return integerKind1
	case integerKind1 == UnboundedInteger:
		return integerKind2
	}
	Violation("kinds " + integerKind1.String() + " and " + integerKind2.String() + " cannot be merged")
	return nil
}
