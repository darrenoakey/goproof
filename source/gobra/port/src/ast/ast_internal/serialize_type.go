// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/Names.scala, the serializers of internal types.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// In Scala, Type.compare (Program.scala) and Names use each other. Go packages cannot, and package names
// imports this package. The serializers only need this package, so they are declared here, and package
// names delegates to them. Hence, they are available to every program that uses internal types.
package internal

import (
	"fmt"
	"strings"

	"gobra-direct/theory"
	"gobra-direct/util"
)

// SerializeType is Names.serializeType(typ: in.Type).
func SerializeType(typ Type) string {
	switch t := typ.(type) {
	case *BoolT:
		return "Bool" + SerializeAddressability(t.Addressability)
	case *StringT:
		return "String" + SerializeAddressability(t.Addressability)
	case *IntT:
		return "Int" + t.Kind.Name() + SerializeAddressability(t.Addressability)
	case *VoidT:
		return ""
	case *PermissionT:
		return "Permission" + SerializeAddressability(t.Addressability)
	case *SortT:
		return "Sort"
	case *ArrayT:
		return "Array" + t.Length.String() + SerializeType(t.Elems) + SerializeAddressability(t.Addressability)
	case *SliceT:
		return "Slice" + SerializeType(t.Elems) + SerializeAddressability(t.Addressability)
	case *MapT:
		return "Map" + SerializeType(t.Keys) + "_" + SerializeType(t.Values) + "_" + SerializeAddressability(t.Addressability)
	case *MathMapT:
		return "Dict" + SerializeType(t.Keys) + "_" + SerializeType(t.Values) + "_" + SerializeAddressability(t.Addressability)
	case *SequenceT:
		return "Sequence" + SerializeType(t.T) + SerializeAddressability(t.Addressability)
	case *SetT:
		return "Set" + SerializeType(t.T) + SerializeAddressability(t.Addressability)
	case *MultisetT:
		return "Multiset" + SerializeType(t.T) + SerializeAddressability(t.Addressability)
	case *OptionT:
		return "Option" + SerializeType(t.T) + SerializeAddressability(t.Addressability)
	case *DefinedT:
		return "Defined" + t.Name + SerializeAddressability(t.Addressability)
	case *PointerT:
		return "Pointer" + SerializeType(t.T) + SerializeAddressability(t.Addressability)
	// we use a dollar sign to mark the beginning and end of the type list to avoid that `Tuple(Tuple(X), Y)` and `Tuple(Tuple(X, Y))` map to the same name:
	case *TupleT:
		return "Tuple$" + serializeTypes(t.Ts) + "$" + SerializeAddressability(t.Addressability)
	case *PredT:
		return "Pred$" + serializeTypes(t.Args) + "$" + SerializeAddressability(t.Addressability)
	case *StructT:
		return "Struct" + SerializeFields(t.Fields.Values()) + SerializeAddressability(t.Addressability)
	case *FunctionT:
		return "Func$" + serializeTypes(t.Args) + "$" + serializeTypes(t.Res) + "$" + SerializeAddressability(t.Addressability)
	case *InterfaceT:
		return "Interface" + t.Name + SerializeAddressability(t.Addressability)
	case *ChannelT:
		return "Channel" + SerializeType(t.Elem) + SerializeAddressability(t.Addressability)
	default:
		util.Violation(fmt.Sprintf("cannot stringify type %v", t))
		panic("unreachable")
	}
}

// serializeTypes is ts.map(serializeType).mkString("").
func serializeTypes(ts []Type) string {
	var sb strings.Builder
	for _, t := range ts {
		sb.WriteString(SerializeType(t))
	}
	return sb.String()
}

// SerializeAddressability is Names.serializeAddressability. The Scala literals are not interpolated, i.e. the dollar
// signs are verbatim: three before `_S_`, but four before `_E_`.
func SerializeAddressability(addr theory.Addressability) string {
	if addr.IsShared() {
		return "$$$_S_$$$"
	}
	return "$$$$_E_$$$"
}

// SerializeFields is Names.serializeFields.
func SerializeFields(fields []*Field) string {
	serialized := make([]string, len(fields))
	for i, f := range fields {
		ghost := "a"
		if f.Ghost {
			ghost = "g"
		}
		serialized[i] = f.Name + "_" + SerializeType(f.Typ) + "_" + ghost
	}
	// we use a dollar sign to mark the beginning and end of the type list to avoid that `Tuple(Tuple(X), Y)` and `Tuple(Tuple(X, Y))` map to the same name:
	return "$" + strings.Join(serialized, "_") + "$"
}
