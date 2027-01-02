// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/library/equality/Equality.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
package equality

import (
	"gobra-direct/translator/library"
	ast "gobra-direct/viper/silver"
)

// Equality is the Go port of the Scala trait Equality extends Generator.
type Equality interface {
	library.Generator
	// Eq returns eq(l, r), where eq(x,y) <==> x == y holds.
	// The Scala default arguments (pos = NoPosition, info = NoInfo, errT = NoTrafos)
	// are supplied explicitly by callers in Go.
	Eq(l ast.Exp, r ast.Exp, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) ast.Exp
}
