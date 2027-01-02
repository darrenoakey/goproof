// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra frontend/info/base/Type.scala, ImportT.
package base

import ast "gobra-direct/ast/frontend"

// ImportT is `case class ImportT(decl: PImport) extends PrettyType(decl.formatted)`.
// The pretty argument is by-name, so `decl.formatted` (PNode's memoized
// `pretty(defaultPrettyPrinter)`) is only forced on the first toString.
// The second constructor argument is kept for the existing Go callers.
type ImportT struct {
	*prettyType
	decl ast.PImport
}

func NewImportT(decl ast.PImport, _ ast.PNodeFormatter) *ImportT {
	return &ImportT{newPrettyType(func() string { return decl.Formatted() }), decl}
}

func (t *ImportT) Decl() ast.PImport { return t.decl }
