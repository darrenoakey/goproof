// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/Names.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// The Scala object Names is this package. It is a leaf package (not part of package translator), because the
// translator context and the encodings, which package translator imports, use it.
//
// Provisional dependencies:
//   - gobra-direct/viper/silver/ast Type with String() (Scala Type.toString, Silver's pretty-printed form). PROVISIONAL.
package names

import (
	"fmt"
	"strings"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/theory"
	"gobra-direct/util"
	vpr "gobra-direct/viper/silver"
)

const (
	// fresh name prefix
	FreshNamePrefix = "fn$$"

	ReturnLabel = "returnLabel"
)

// Hash hashes the argument. The result is a valid Viper name if prepended with a valid starting character.
// For instance, the first character of the result may be a digit.
func Hash(s string) string { return sourcebase.NamesHash(s) }

// InterfaceMethodCopy is InterfaceMethod.copy.
// To copy an interface method, the copied method must use a method proxy returned from this function.
// ext must not contain '$'.
func InterfaceMethodCopy(proxy *in.MethodProxy, ext string) *in.MethodProxy {
	return in.NewMethodProxy(proxy.Name, proxy.UniqueName+"$itfcopy$"+ext, proxy.Info)
}

// InterfaceMethodOrigin is InterfaceMethod.origin. It returns the original proxy for a copy or not copied proxy.
func InterfaceMethodOrigin(proxy *in.MethodProxy) *in.MethodProxy {
	splits := splitDollar(proxy.UniqueName)
	if len(splits) > 2 && splits[len(splits)-2] == "itfcopy" {
		originUniqueName := strings.Join(splits[:len(splits)-2], "$")
		return in.NewMethodProxy(proxy.Name, originUniqueName, proxy.Info)
	}
	return proxy // no match
}

// splitDollar is s.split('$'): unlike strings.Split, it drops trailing empty strings if there is a match.
func splitDollar(s string) []string {
	splits := strings.Split(s, "$")
	if len(splits) == 1 {
		return splits
	}
	for len(splits) > 0 && splits[len(splits)-1] == "" {
		splits = splits[:len(splits)-1]
	}
	return splits
}

// SerializeType stands for the two overloads of Scala's serializeType. It dispatches on whether t is a Gobra
// internal type or a Viper type.
func SerializeType(t any) string {
	switch t := t.(type) {
	case in.Type:
		return SerializeInternalType(t)
	case vpr.Type:
		return SerializeViperType(t)
	default:
		util.Violation(fmt.Sprintf("cannot stringify type %v", t))
		panic("unreachable")
	}
}

var viperTypeSanitizer = strings.NewReplacer(
	"[", "_",
	"]", "",
	",", "", // a parameterized Viper type uses comma-space separated types if there are multiple
	" ", "",
)

// SerializeViperType is serializeType(t: vpr.Type). It sanitizes the type name to a valid Viper name.
func SerializeViperType(t vpr.Type) string {
	return viperTypeSanitizer.Replace(t.String())
}

// SerializeInternalType is serializeType(typ: in.Type). The serializers of internal types are declared in
// package ast_internal, because Type.compare uses them.
func SerializeInternalType(typ in.Type) string { return in.SerializeType(typ) }

// SerializeAddressability is serializeAddressability.
func SerializeAddressability(addr theory.Addressability) string {
	return in.SerializeAddressability(addr)
}

// SerializeFields is serializeFields.
func SerializeFields(fields []*in.Field) string { return in.SerializeFields(fields) }

// assert
const AssertFunc = "assertArg1"

func TypedAssertFunc(t vpr.Type) string { return "assertArg2_" + SerializeViperType(t) }

const (
	// equality
	EqualityDomain = "Equality"
	EqualityFunc   = "eq"

	// embedding domain
	EmbeddingDomain    = "Emb"
	EmbeddingBoxFunc   = "box"
	EmbeddingUnboxFunc = "unbox"

	// polymorph-value domain
	PolyValueDomain    = "Poly"
	PolyValueBoxFunc   = "box"
	PolyValueUnboxFunc = "unbox"
)

// closures
const (
	ClosureDomain         = "Closure"
	ClosureArg            = "closure"
	ClosureNilFunc        = "closureNil"
	ClosureGetter         = "closureGet"
	ClosureCall           = "closureCall"
	ClosureImplementsFunc = "closureImplements"
	ClosureProofIterator  = "closureProofIterator"
)

func ClosureCaptVar(i int) string { return fmt.Sprintf("captVar%d", i) }
func ClosureCaptVarDomFunc(i int, typ vpr.Type) string {
	return ClosureCaptVar(i) + ClosureDomain + "_" + SerializeViperType(typ)
}
func ClosureImplementsParam(i int) string { return fmt.Sprintf("param%d", i) }

// interface
const (
	EmptyInterface   = "empty_interface"
	ToInterfaceFunc  = "toInterface"
	TypeOfFunc       = "typeOfInterface"
	DynamicPredicate = "dynamic_pred"
	ImplicitThis     = "thisItf"
)

// pointer
func PointerField(t vpr.Type) string { return "val$_" + SerializeViperType(t) }

const (
	// struct
	SharedStructDomain   = "ShStruct"
	SharedStructDfltFunc = "shStructDefault"

	// types
	TypesDomain   = "Types"
	StringsDomain = "String"
	MapsDomain    = "GobraMap"

	// tuples
	TupleDomain = "Tuple"

	// array
	SharedArrayDomain   = "ShArray"
	ArrayConversionFunc = "arrayConversion"
	ArrayDefaultFunc    = "arrayDefault"
	ArrayNilFunc        = "arrayNil"

	// slices
	FullSliceFromArray = "sfullSliceFromArray"
	FullSliceFromSlice = "sfullSliceFromSlice"
	SliceConstruct     = "sconstruct"
	SliceDefaultFunc   = "sliceDefault"
	SliceFromArray     = "ssliceFromArray"
	SliceFromSlice     = "ssliceFromSlice"
	SliceToSequence    = "ssliceToSeq"

	// sequences
	EmptySequenceFunc = "sequenceEmpty"

	// predicate
	PredDomain = "Pred"
)

// domain
func DfltDomainValue(domainName string) string { return "dflt" + domainName }

// adt
func DfltAdtValue(adtName string) string                    { return adtName + "_dflt" }
func TagAdtFunction(adtName string) string                  { return adtName + "_tag" }
func DestructorAdtName(adtName, argumentName string) string { return adtName + "_" + argumentName }
func ConstructorAdtName(adtName, clause string) string      { return adtName + "_" + clause }
func AdtClauseTagFunction(adtName, clause string) string    { return adtName + "_" + clause + "_tag" }

const (
	// unknown values
	UnknownValuesDomain = "UnknownValueDomain"
	UnknownValueFunc    = "unknownValue"

	// built-in members
	BuiltInMember = "built_in"

	// ints
	BitwiseAnd = "intBitwiseAnd"
	BitwiseOr  = "intBitwiseOr"
	BitwiseXor = "intBitwiseXor"
	BitClear   = "intBitClear"
	ShiftLeft  = "intShiftLeft"
	ShiftRight = "intShiftRight"
	BitwiseNeg = "intBitwiseNeg"
	IntDiv     = "goIntDiv"
	IntMod     = "goIntMod"
)
