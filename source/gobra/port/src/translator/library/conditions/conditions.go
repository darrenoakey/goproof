// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/library/conditions/Conditions.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
package conditions

import (
	"gobra-direct/reporting"
	"gobra-direct/translator/library"
	ast "gobra-direct/viper/silver"
)

// Conditions is the Go port of the Scala trait Conditions extends Generator.
type Conditions interface {
	library.Generator
	// Assert returns true, but asserts that the argument holds.
	Assert(x ast.Exp) ast.Exp
	// AssertWithReason is the Scala overload assert(x, reasonT).
	AssertWithReason(x ast.Exp, reasonT func(*reporting.SourceVerifierInfo, ast.ErrorReason) reporting.VerificationError) (ast.Exp, reporting.ErrorTransformer)
	// AssertCond returns exp, but asserts that cond holds (Scala overload assert(cond, exp, reasonT)).
	AssertCond(cond ast.Exp, exp ast.Exp, reasonT func(*reporting.SourceVerifierInfo, ast.ErrorReason) reporting.VerificationError) (ast.Exp, reporting.ErrorTransformer)
}
