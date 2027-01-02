// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/GlobalEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
package typeless

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// GlobalEncoding encodes the declarations of global constants.
type GlobalEncoding struct {
	combinators.Encoding
}

var _ combinators.Encoding = (*GlobalEncoding)(nil)

// NewGlobalEncoding mirrors `new GlobalEncoding`.
func NewGlobalEncoding() *GlobalEncoding {
	e := &GlobalEncoding{}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// Member passes a global constant declaration to the fixpoint component, which emits the generated
// domain when it is finalized. The declaration itself has no Viper members. As upstream, there is no
// fallback to the super implementation.
//
// Evaluating the partial function creates the domain, hence it must be evaluated once per declaration.
func (e *GlobalEncoding) Member(ctx combinators.Context) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]] {
	return func(x in.Member) (util.MemberWriter[[]vpr.Member], bool) {
		gc, ok := x.(*in.GlobalConstDecl)
		if !ok {
			return util.MemberWriter[[]vpr.Member]{}, false
		}
		ctx.Fixpoint().Create(gc, ctx)
        if util.ScopedSourceMemberWriterContext(ctx){return util.SourceMemberEmptyWriter(),true}
		return util.UnitWriter[util.MemberKind]([]vpr.Member{}), true
	}
}
