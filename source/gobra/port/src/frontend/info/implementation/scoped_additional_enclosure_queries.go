// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: TypeInfoImpl.scala:97,105; Enclosing.scala:53-58,72-73,123-124,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/rt"
)

// Source enclosingInvariant starts from a unique parent, not the original
// expression. Preserve the original two calls to the same cached enclosingExpr
// attribute (guard isDefined and selected branch get), in the same scope.
func (e *scopedExprSafety) EnclosingInvariantIn(s *sourcebase.AttributeScope,n ast.PExpression) ast.PExpression {
    if parents:=e.parent.Apply(n);len(parents)==1 {
        p:=parents[0]
        if e.enclosingExpr.ApplyIn(s,p).Defined {
            result:=e.enclosingExpr.ApplyIn(s,p)
            if !result.Defined{panic(rt.NewNoSuchElementException("None.get"))}
            return result.Value
        }
    }
    return n
}

func (t *TypeInfoImpl) ScopedEnclosingInvariantNodeIn(s *sourcebase.AttributeScope,n ast.PExpression) ast.PExpression {
    if s==nil{panic("scoped enclosing invariant requires its actual request scope")}
    return t.requireScopedOwner().exprSafety.EnclosingInvariantIn(s,n)
}

// The original public function query is the already retained distinct
// function-only attribute, not the enclosingFunctionOrMethod projection.
func (t *TypeInfoImpl) ScopedEnclosingFunctionIn(s *sourcebase.AttributeScope,n ast.PNode) (*ast.PFunctionDecl,bool) {
    if s==nil{panic("scoped enclosing function requires its actual request scope")}
    return t.requireScopedOwner().enclosingSlice.TryEnclosingFunctionIn(s,n)
}
