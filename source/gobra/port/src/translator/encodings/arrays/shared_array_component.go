// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/arrays/SharedArrayComponent.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
package arrays

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// SharedArrayComponent is the Go port of the Scala trait SharedArrayComponent extends Generator.
// Scala curried parameter lists are flattened to positional parameters in Go.
type SharedArrayComponent interface {
	library.Generator

	// Typ returns type of exclusive-array domain.
	Typ(t *ComponentParameter, ctx context.Context) vpr.Type

	// Get is the getter of shared-array domain.
	Get(base vpr.Exp, idx vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// Nil is the nil of shared-struct domain.
	Nil(t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// Length is the length of shared-array domain.
	Length(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// Box is boxing in the context of the shared-array domain.
	Box(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp

	// Unbox is unboxing in the context of the shared-array domain.
	Unbox(arg vpr.Exp, t *ComponentParameter, src in.Node, ctx context.Context) vpr.Exp
}
