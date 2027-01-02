// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/slices/Slices.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Every Viper name is bound to the flat gobra-direct/viper/silver package; concrete nodes are pointers.
//
// Provisional dependencies:
//   - gobra-direct/translator/library Generator: Finalize has to take func(silver.Member).
//
// Return types follow the Scala trait exactly: cap and loc return vpr.Exp; array, len and offset return
// *vpr.DomainFuncApp. Go requires an identical method signature in the implementation, so SlicesImpl matches.
package slices

import (
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// Slices mirrors trait Slices extends Generator.
type Slices interface {
	library.Generator

	Array(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp

	Cap(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp

	Len(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp

	Loc(base vpr.Exp, index vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp

	Offset(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp

	Typ(typ vpr.Type) *vpr.DomainType
}
