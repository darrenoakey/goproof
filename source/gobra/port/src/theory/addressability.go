// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/theory/Addressability.scala.
package theory

// Addressability is Gobra's two-value shared/exclusive modifier.
type Addressability bool

const (
	Shared    Addressability = true
	Exclusive Addressability = false
)

func (a Addressability) IsShared() bool    { return bool(a) }
func (a Addressability) IsExclusive() bool { return !a.IsShared() }
func (a Addressability) Pretty() string {
	if a.IsShared() {
		return "@"
	}
	return "°"
}

// String preserves Scala's default case-object names, distinct from Pretty.
func (a Addressability) String() string {
	if a.IsShared() {
		return "Shared"
	}
	return "Exclusive"
}

const PointerBase = Shared

func Field(structAddressability Addressability) Addressability {
	return structAddressability
}

func ArrayElement(arrayAddressability Addressability) Addressability {
	return arrayAddressability
}

// ArrayElement propagates its receiver's modifier unchanged.
const SliceElement = PointerBase

const (
	MapKey                   = Exclusive
	MapValue                 = Exclusive
	MathDataStructureElement = Exclusive
	ChannelElement           = Exclusive
)

func Underlying(definedAddressability Addressability) Addressability {
	return definedAddressability
}

const (
	SharedVariable    = Shared
	ExclusiveVariable = Exclusive
	parameter         = Exclusive
	InParameter       = parameter
	OutParameter      = parameter
	Receiver          = parameter

	RValue = Exclusive

	BoundVariable = RValue
	Constant      = RValue
	Wildcard      = RValue

	Dereference = PointerBase
)

func FieldLookup(receiver Addressability) Addressability {
	return Field(receiver)
}

func ArrayLookup(receiver Addressability) Addressability {
	return ArrayElement(receiver)
}

const (
	SliceLookup    = SliceElement
	VariadicLookup = SliceElement
	MapLookup      = MapValue

	Reference = RValue
	SliceExpr = RValue

	CallResult          = RValue
	ConversionResult    = RValue
	TypeAssertionResult = RValue
	Receive             = RValue

	DefaultValue = RValue
	Literal      = RValue
	Iota         = RValue
	Unit         = RValue
	Nil          = RValue

	MathDataStructureLookup = MathDataStructureElement
)

func Unfolding(bodyAddressability Addressability) Addressability {
	return bodyAddressability
}

func Asserting(bodyAddressability Addressability) Addressability {
	return bodyAddressability
}

func Let(bodyAddressability Addressability) Addressability {
	return bodyAddressability
}

const (
	Old       = RValue
	Make      = Exclusive
	ExprInAcc = Exclusive
)
