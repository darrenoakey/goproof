// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/Errors.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl. Scala's `lazy val (errors, missingImplProofs)` is a
// pair computed once after successful initialization; both accessors share the same retryable lazy product.
package implementation

import (
	ast "gobra-direct/ast/frontend"
    info "gobra-direct/frontend/info"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/viper/rt"
)

type errorsProduct struct {
	errors     []sourcebase.Message
	missing    []info.MissingImplProof
}

type errorsState struct {
	result rt.Lazy[errorsProduct]
}

// ErrorsResult mirrors the lazy pair, computed on first use.
func (t *TypeInfoImpl) errorsResult() errorsProduct {
	return t.errors.result.Get(func() errorsProduct {
		var partial []sourcebase.Message
		// collectMessages(tree) { case m: PNode => ... } visits every node of the tree.
		for _, node := range t.tree.Nodes() {
			m, ok := node.(ast.PNode)
			if !ok {
				continue
			}
			var wellDef []sourcebase.Message
			switch n := m.(type) {
			case *ast.PProgram:
				wellDef = t.WellDefProgram(n).Out()
			case ast.PImport:
				wellDef = t.WellDefImport(n).Out()
			case ast.PMember:
				wellDef = t.WellDefMember(n).Out()
			case ast.PStatement:
				wellDef = t.WellDefStmt(n).Out()
			case ast.PExpressionAndType:
				wellDef = t.WellDefExprAndType(n).Out()
			case ast.PExpression:
				wellDef = t.WellDefExpr(n).Out()
			case ast.PType:
				wellDef = t.WellDefType(n).Out()
			case ast.PIdnNode:
				wellDef = t.WellDefID(n).Out()
			case ast.PMisc:
				wellDef = t.WellDefMisc(n).Out()
			case ast.PSpecification:
				wellDef = t.WellDefSpec(n).Out()
			case ast.PLabelNode:
				wellDef = t.WellDefLabel(n).Out()
			default:
				wellDef = nil
			}
			ghostSeparated := t.WellGhostSeparated(m).Out()
			partial = append(partial, wellDef...)
			partial = append(partial, ghostSeparated...)
		}
		if len(partial) == 0 {
			missing, msgs, ok := t.wellImplementationProofs()
			if !ok {
				return errorsProduct{errors: msgs}
			}
			return errorsProduct{missing: missing}
		}
		return errorsProduct{errors: partial}
	})
}

// Errors mirrors `lazy val (errors, ...)._1`: the type-checking errors of the package.
func (t *TypeInfoImpl) Errors() []sourcebase.Message { return t.errorsResult().errors }

// MissingImplProofs mirrors `lazy val (..., missingImplProofs: Vector[(Type, InterfaceT, MethodImpl, MethodSpec)])._2`.
func (t *TypeInfoImpl) MissingImplProofs() []info.MissingImplProof { return t.errorsResult().missing }

