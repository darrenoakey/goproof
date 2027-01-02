// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/interfaces/PolymorphValueComponent.scala.
//
// The shared library.Generator must use flat Silver members.

package interfaces

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library"
	vpr "gobra-direct/viper/silver"
)

// PolymorphValueComponent is a polymorphic value that can fit all countable types.
type PolymorphValueComponent interface {
	library.Generator

	// Typ returns the type of the polymorphic value.
	Typ(ctx context.Context) vpr.Type

	// Box puts the expression into a polymorphic value.
	Box(arg vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp

	// Unbox extracts an expression of the given type from the polymorphic value.
	Unbox(arg vpr.Exp, typ in.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) vpr.Exp
}
