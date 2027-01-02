// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Scala PartialFunction.apply as used by Gobra's total applications such as
// `typeEncoding.X(this)(x)` (Context.scala:60-110) and `typ(ctx)(t)` (StructEncoding.scala:302).
// A partial function applied outside its domain throws scala.MatchError, which rt.NewMatchError mirrors.
// Only the guarded total-apply sites use this helper. Pattern-lift sites (TypeEncoding.scala:419-462)
// must use the comma-ok form instead, as they never throw.
package util

import "gobra-direct/viper/rt"

// MustApply applies pf to x and panics with a MatchError when pf is undefined at x.
func MustApply[X, Y any](pf rt.PF[X, Y], x X) Y {
	r, ok := pf(x)
	if !ok {
		panic(rt.NewMatchError(x))
	}
	return r
}

// MustApplyOf is the explicit-function-type form of MustApply, used where the
// partial function is a rt.PF value obtained from a method call.
func MustApplyOf[X, Y any](pf rt.PF[X, Y], x X) Y {
	return MustApply(pf, x)
}
