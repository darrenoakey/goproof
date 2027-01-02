// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/separation/GhostSeparation.scala
// at baa53cceb32035d0edf36bad9f132a92a16d8d06: the self type `this: TypeInfoImpl =>`.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info/implementation/typing/ghost/separation"
)

var _ separation.GhostSeparationContext = (*TypeInfoImpl)(nil)

// ClosureImplProofCall is `closureImplProofCallAttr(p)`.
func (t *TypeInfoImpl) ClosureImplProofCall(p *ast.PClosureImplProof) *ast.PInvoke {
	return t.closureImplProofCallAttr().Apply(p)
}

// ReturnParameters is `returnParamsAndTypes(n).map(_._2)`.
func (t *TypeInfoImpl) ReturnParameters(n *ast.PReturn) []ast.PParameter {
	pairs := t.ReturnParamsAndTypes(n)
	params := make([]ast.PParameter, len(pairs))
	for i, pair := range pairs {
		params[i] = pair.Param
	}
	return params
}
