// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/Executability.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package property

import (
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
)

// Executability is the Scala trait Executability with self type TypeInfoImpl.
type Executability struct {
	// Resolve is TypeInfoImpl.resolve: PExpressionOrType => Option[AstPattern.Pattern]
	// (AmbiguityResolution.scala). A nil Pattern with ok=false is Scala's None.
	Resolve func(n ast.PExpressionOrType) (ap.Pattern, bool)
}

// IsExecutable mirrors `createBinaryProperty("executable"){ case n: PInvoke =>
// resolve(n) match { case Some(fc: ap.FunctionCall) => fc.callee match { case _:
// ap.DomainFunction => false; case _ => true } case Some(_: ap.ClosureCall) => true;
// case _ => false } case _: PReceive => true; case _ => false }`.
func (e *Executability) IsExecutable() Property[ast.PExpression] {
	return CreateBinaryProperty[ast.PExpression]("executable", func(n ast.PExpression) bool {
		switch node := n.(type) {
		case *ast.PInvoke:
			resolved, ok := e.Resolve(node)
			if !ok {
				return false
			}
			switch call := resolved.(type) {
			case *ap.FunctionCall:
				if _, isDomain := call.Callee.(*ap.DomainFunction); isDomain {
					return false
				}
				return true
			case *ap.ClosureCall:
				return true
			default:
				return false
			}
		case *ast.PReceive:
			return true
		default:
			return false
		}
	})
}

// IsBuildIn mirrors `createBinaryProperty("built-in"){ case _: PBuildIn => true; case _ => false }`.
func (e *Executability) IsBuildIn() Property[ast.PExpression] {
	return CreateBinaryProperty[ast.PExpression]("built-in", func(n ast.PExpression) bool {
		_, ok := n.(ast.PBuildIn)
		return ok
	})
}
