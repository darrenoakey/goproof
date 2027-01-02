// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/tuples/Tuples.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Dependencies:
//   - gobra-direct/translator/library Generator, whose Finalize takes the flat silver Member.
//   - gobra-direct/viper/silver (flat): Exp, Type, Position, Info, ErrorTrafo, *DomainFuncApp, *DomainType.
package tuples

import (
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// Tuples mirrors trait Tuples extends Generator. The curried metadata parameters are flattened.
type Tuples interface {
	library.Generator

	Typ(args []vpr.Type) *vpr.DomainType

	Create(args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp

	Get(arg vpr.Exp, index int, arity int, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp
}
