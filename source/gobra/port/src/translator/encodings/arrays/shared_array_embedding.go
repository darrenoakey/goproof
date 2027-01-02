// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/arrays/SharedArrayEmbedding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
package arrays

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	vpr "gobra-direct/viper/silver"
)

// SharedArrayEmbedding is the Go port of the Scala trait SharedArrayEmbedding.
// Scala curried parameter lists (arg, typ)(src)(ctx) are flattened to positional
// parameters in Go.
type SharedArrayEmbedding interface {
	// Box is boxing in the context of the shared-array domain.
	Box(arg vpr.Exp, typ *in.ArrayT, src in.Node, ctx context.Context) vpr.Exp

	// Unbox is unboxing in the context of the shared-array domain.
	Unbox(arg vpr.Exp, typ *in.ArrayT, src in.Node, ctx context.Context) vpr.Exp
}
