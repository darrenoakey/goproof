// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/combinators/Encoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Translation notes (behaviour preserved):
//   - Scala `trait Encoding extends TypeEncoding` with the single `final def typ` (PartialFunction.empty)
//     becomes a Go interface (Encoding) plus its concrete implementation EncodingImpl, because the
//     landed consumers use it both nominally (typeless encodings embed `combinators.Encoding`) and
//     need the trait body (the empty Typ). EncodingImpl embeds TypeEncodingImpl and overrides Typ.
//   - Scala `@unused ctx` is `_ Context`.

package combinators

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/util"
	vpr "gobra-direct/viper/silver"
)

// Encoding mirrors trait Encoding extends TypeEncoding: an Encoding that is not associated with a
// type, does not encode types or things associated with types.
type Encoding interface {
	TypeEncoding
}

// EncodingImpl carries the trait body of Encoding.
type EncodingImpl struct {
	TypeEncodingImpl
}

// Typ is Scala `final def typ(@unused ctx: Context): in.Type ==> vpr.Type = PartialFunction.empty`.
func (*EncodingImpl) Typ(Context) util.PartialFunction[in.Type, vpr.Type] {
	return util.EmptyPartialFunction[in.Type, vpr.Type]()
}
