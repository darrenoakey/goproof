// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/unknowns/UnknownValues.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Naming note: the Scala method is spelled `unkownValue` (sic). The Go method is UnknownValue, with the same
// semantics; only the spelling changes.
//
// Dependencies:
//   - gobra-direct/translator/library Generator, whose Finalize takes the flat silver Member.
//   - gobra-direct/viper/silver (flat): Exp, Type, Position, Info, ErrorTrafo.
package unknowns

import (
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// UnknownValues mirrors trait UnknownValues extends Generator.
type UnknownValues interface {
	library.Generator

	// UnknownValue returns an unknown value of type t.
	UnknownValue(t vpr.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp
}
