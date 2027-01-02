// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/library/arrays/Arrays.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
package arrays

import (
	"gobra-direct/translator/library"
	ast "gobra-direct/viper/silver"
)

// Arrays is the Go port of the Scala trait Arrays extends Generator.
// Scala default arguments (pos, info, errT) are supplied explicitly by callers in Go.
type Arrays interface {
	library.Generator
	Len(a ast.Exp, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) ast.Exp
	Loc(a ast.Exp, i ast.Exp, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) ast.Exp
	Typ(t ast.Type) ast.Type
}
