// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/outlines/Outlines.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Provisional dependencies:
//   - gobra-direct/translator/library Generator (resolved). gobra-direct/util BackendAnnotation (resolved).
//   - vpr.Exp, vpr.Stmt, vpr.LocalVar, vpr.Position, vpr.Info, vpr.ErrorTrafo (flat Silver API).
//   - Scala default arguments (NoPosition, NoInfo, NoTrafos) are supplied explicitly by Go callers.
package outlines

import (
	"gobra-direct/translator/library"
	gobrautil "gobra-direct/util"
	vpr "gobra-direct/viper/silver"
)

// Outlines mirrors trait Outlines extends Generator.
type Outlines interface {
	library.Generator

	// Outline moves code `body` into a generated method with name `name`, preconditions `pres`, and
	// postconditions `posts`. It returns a call to the generated method.
	Outline(
		name string,
		pres []vpr.Exp,
		posts []vpr.Exp,
		annotations []gobrautil.BackendAnnotation,
		body vpr.Stmt,
		trusted bool,
		pos vpr.Position,
		info vpr.Info,
		errT vpr.ErrorTrafo,
	) vpr.Stmt

	// OutlineWithoutBody generates a method with name `name`, preconditions `pres`, and postconditions `posts`
	// that takes `arguments`; `modifies` specifies which of them are modified. It returns a call to the method.
	OutlineWithoutBody(
		name string,
		pres []vpr.Exp,
		posts []vpr.Exp,
		annotations []gobrautil.BackendAnnotation,
		arguments []*vpr.LocalVar,
		modifies []*vpr.LocalVar,
		pos vpr.Position,
		info vpr.Info,
		errT vpr.ErrorTrafo,
	) vpr.Stmt
}
