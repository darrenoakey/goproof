// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/BoolEncoding.scala.
//
// Dependencies are ported under port/src. This translation is source-only and uncompiled.
package encodings

import (
	"gobra-direct/viper/rt"
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	vpr "gobra-direct/viper/silver"
)

// BoolEncoding is the leaf type encoding for Gobra's bool type.
type BoolEncoding struct {
	combinators.LeafTypeEncoding
}

// NewBoolEncoding mirrors Scala's `new BoolEncoding`, wiring virtual self-dispatch
// so inherited leaf behavior consults this encoding's Typ method.
func NewBoolEncoding() *BoolEncoding {
	e := &BoolEncoding{}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

var _ combinators.LeafTypeEncoding = (*BoolEncoding)(nil)

// Typ translates a Gobra bool type into a Viper type: Bool when exclusive, Ref when shared.
func (e *BoolEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := pointerContext(leafCtx)
	return util.NewPartialFunction(
		func(t in.Type) bool {
			t, _ = context.MatchAddressability(t)
			return context.MatchBool(ctx, t)
		},
		func(t in.Type) vpr.Type {
			t, m := context.MatchAddressability(t)
			if !context.MatchBool(ctx, t) {
				panic(rt.NewMatchError(t))
			}
			if m == theory.Exclusive {
				return vpr.Bool
			}
			return vpr.Ref
		},
	)
}

// Expression encodes exclusive bool literals and default values as values that
// do not occupy an identifiable location in memory.
//
// To avoid conflicts with other encodings, a leaf encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values
func (e *BoolEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := pointerContext(leafCtx)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.DfltVal:
			if context.MatchBool(ctx, n.GetTyp()) && n.GetTyp().GetAddressability() == theory.Exclusive {
				return util.CodeUnit(combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp { return vpr.BoolLitObj.Apply(false, pos, info, errT) }, n)), true
			}
		case *in.BoolLit:
			return util.CodeUnit(combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp { return vpr.BoolLitObj.Apply(n.B, pos, info, errT) }, n)), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}
