// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/separation/GhostSeparation.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package separation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
)

// GhostSeparationContext is the TypeInfoImpl self type projected onto the operations
// used by ghost separation, avoiding an import of implementation from this package.
// The context is the type-info instance recorded on locally declared symbols.
type GhostSeparationContext interface {
	GhostTypingContext
	GhostAssignabilityContext
	st.ExternalTypeInfo
	IsWellDefined(ast.PNode) bool
	ChildrenWellDefined(ast.PNode) bool
	ReturnParameters(*ast.PReturn) []ast.PParameter
}

// GhostSeparation combines the well-definedness, typing and assignability methods
// on one receiver. Its attributes are scoped to a single type-info instance.
type GhostSeparation struct {
	ctx     GhostSeparationContext
	typing  ghostTypingAttrs
	wellDef ghostWellDefAttrs
}

var _ GhostClassifier = (*GhostSeparation)(nil)

// NewGhostSeparation creates the ghost-separation analysis for one type-info instance.
func NewGhostSeparation(ctx GhostSeparationContext) *GhostSeparation {
	return &GhostSeparation{ctx: ctx}
}
