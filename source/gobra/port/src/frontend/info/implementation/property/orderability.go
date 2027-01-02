// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/Orderability.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package property

import (
	"gobra-direct/frontend/info/base"
)

// Orderability is the Scala trait Orderability with self type TypeInfoImpl.
type Orderability struct {
	// UnderlyingType is TypeInfoImpl.underlyingType: Type => Type (UnderlyingType.scala).
	UnderlyingType func(base.Type) base.Type
}

// OrderedType mirrors `createBinaryProperty("ordered"){ case Single(st) => underlyingType(st) match {
// case _: IntT => true; case PermissionT => true; case _: FloatT => true; case StringT => true;
// case _ => false } case _ => false }`.
//
// `Single` is the TypeContext extractor: for an InternalSingleMulti it yields the single
// type, for an InternalTupleT or unknown type it is not defined, and for any other type
// it yields the type itself. `PermissionT` and `StringT` are Scala case objects, which
// the port binds to unexported singleton structs; IsPermissionT and IsStringT are the
// exported form of the case-object pattern. `_: IntT` and `_: FloatT` are subtype patterns.
func (o *Orderability) OrderedType() Property[base.Type] {
	return CreateBinaryProperty[base.Type]("ordered", func(t base.Type) bool {
		st, defined := base.Single.Unapply(t)
		if !defined {
			return false
		}
		underlying := o.UnderlyingType(st)
		switch {
		case isIntT(underlying):
			return true
		case base.IsPermissionT(underlying):
			return true
		case isFloatT(underlying):
			return true
		case base.IsStringT(underlying):
			return true
		default:
			return false
		}
	})
}

func isIntT(t base.Type) bool { _, ok := t.(*base.IntT); return ok }

func isFloatT(t base.Type) bool { _, ok := t.(base.FloatT); return ok }
