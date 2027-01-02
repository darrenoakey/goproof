// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/fixpoints/Fixpoint.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Provisional dependencies:
//   - Context: declared as a narrow interface here instead of importing gobra-direct/translator/context,
//     because translator/context imports this package (Go forbids the cycle). It lists only the Scala
//     Context members FixpointImpl uses (typ, expression). context.Context satisfies it structurally.
//     Expression(...).Res assumes the port's CodeWriter exposes its result as Res. PROVISIONAL.
//   - gobra-direct/translator/library Generator (resolved: translator/library/generator.go).
//   - gobra-direct/ast/ast_internal GlobalConst, GlobalConstDecl (resolved in port/src/ast/internal/program.go).
package fixpoints

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/library"
	"gobra-direct/translator/util"
	vpr "gobra-direct/viper/silver"
)

// Context is the subset of the translator context used by the fixpoint encoding.
type Context interface {
	Typ(x in.Type) vpr.Type
	Expression(x in.Expr) util.CodeWriter[vpr.Exp]
}

// Fixpoint mirrors trait Fixpoint extends Generator.
type Fixpoint interface {
	library.Generator

	// Create generates the encoding of the global constant declaration gc.
	Create(gc *in.GlobalConstDecl, ctx Context)

	// Get returns an application of the domain function that reads the global constant gc.
	Get(gc in.GlobalConst, ctx Context) *vpr.DomainFuncApp
}
