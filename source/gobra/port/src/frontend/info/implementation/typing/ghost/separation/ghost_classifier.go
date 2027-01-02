// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/separation/GhostClassifier.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package separation

import ast "gobra-direct/ast/frontend"

// GhostClassifier describes how the front end classifies ghost constructs.
// IsExprGhost is the predicate ExprGhostTyping(expr).IsGhost().
type GhostClassifier interface {
	IsMemberGhost(ast.PMember) bool
	IsStmtGhost(ast.PStatement) bool
	IsExprGhost(ast.PExpression) bool
	ExprGhostTyping(ast.PExpression) GhostType
	IsTypeGhost(ast.PType) bool
	IsIdGhost(ast.PIdnNode) bool
	IsParamGhost(ast.PParameter) bool
	IsGhostLocation(ast.PExpression) bool
	IsStructClauseGhost(ast.PStructClause) bool
	IsInterfaceClauseGhost(ast.PInterfaceClause) bool
	ExpectedReturnGhostTyping(*ast.PReturn) GhostType
	ExpectedArgGhostTyping(*ast.PInvoke) GhostType
	ExpectedClosureSpecArgGhostTyping(*ast.PClosureSpecInstance) GhostType
	IsExprPure(ast.PExpression) bool
}
