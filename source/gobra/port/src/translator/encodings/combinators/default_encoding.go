// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/combinators/DefaultEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Translation notes (behaviour preserved):
//   - Scala `trait DefaultEncoding` becomes a Go interface; the landed context package already
//     stores it nominally (`defaultEncoding combinators.DefaultEncoding`) and implements it with an
//     unexported struct (translator/context/dflt_translator_config.go dfltDefaultEncoding).
//   - Scala curried `def method(x: in.Method)(ctx: Context): MemberWriter[vpr.Method]` becomes
//     `Method(x *in.Method, ctx Context) util.MemberWriter[*vpr.Method]`: the curried argument groups
//     are flattened into one parameter list with the same order (node first, context second), exactly
//     as the landed implementation and the landed callers (translator/encodings/interfaces:
//     `ctx.DefaultEncoding().Method(p, ctx)`) already do.
//   - Scala `Vector[vpr.Function]` becomes []*vpr.Function, as in translator/context/context.go.
//
// Boundary note for the integration owner: the Scala `ctx: Context` is translator/context.Context.
// Go interface satisfaction needs the parameter type to be identical on both sides, and this package
// cannot import translator/context (context imports combinators). The parameter is therefore the
// consumer-side subset combinators.Context (see type_encoding.go); translator/context should make
// its Context usable here either by having dfltDefaultEncoding take combinators.Context, or by
// embedding combinators.Context in context.Context. Callers in translator/encodings/interfaces pass
// a context.Context, so context.Context must be assignable to combinators.Context.

package combinators

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/util"
	vpr "gobra-direct/viper/silver"
)

// DefaultEncoding mirrors trait viper.gobra.translator.encodings.combinators.DefaultEncoding: the
// encoding of members that is independent of any type. The translator context provides it through
// ctx.defaultEncoding.
type DefaultEncoding interface {
	Method(x *in.Method, ctx Context) util.MemberWriter[*vpr.Method]

	Function(x *in.Function, ctx Context) util.MemberWriter[*vpr.Method]

	PureMethod(x *in.PureMethod, ctx Context) util.MemberWriter[*vpr.Function]

	PureFunction(x *in.PureFunction, ctx Context) util.MemberWriter[*vpr.Function]

	MPredicate(x *in.MPredicate, ctx Context) util.MemberWriter[*vpr.Predicate]

	FPredicate(x *in.FPredicate, ctx Context) util.MemberWriter[*vpr.Predicate]

	GlobalVarDeclaration(x *in.GlobalVarDecl, ctx Context) util.MemberWriter[[]*vpr.Function]
}
