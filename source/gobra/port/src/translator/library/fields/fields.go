// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/library/fields/Fields.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
package fields

import (
	internal "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/library"
	ast "gobra-direct/viper/silver"
)

// Fields is the Go port of the Scala trait Fields extends Generator.
type Fields interface {
	library.Generator
	Field(t internal.Type, ctx Context) *ast.Field
}

// Context is the narrow view of translator/context.Context that Field needs.
// context.Context satisfies it structurally; depending on this interface instead of
// the context package breaks the translator/context <-> library/fields import cycle.
type Context interface {
	Typ(x internal.Type) ast.Type
}
