// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Enclosing.scala:258-304. Dormant actual Desugar free-variable queries.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// The real lowering operation supplies its existing scope. These methods
// project the concrete owner's retained source attributes, not an ordinary
// TypeInfo cache or a fresh parameter cache per query. The returned native
// vector contains the exact source occurrences and order, but does not expose
// mutable storage from the retained memo.
func (t *TypeInfoImpl) ScopedFreeVariablesIn(s *sourcebase.AttributeScope,n ast.PNode) []ast.PIdnNode {
    return t.ScopedFreeVariablesSourceIn(s,n).Values()
}
func (t *TypeInfoImpl) ScopedFreeVariablesSourceIn(s *sourcebase.AttributeScope,n ast.PNode) util.SourceWriterEffectVector[ast.PIdnNode] {
    if s==nil { panic("scoped free variables require their actual request scope") }
    o:=t.requireScopedOwner()
    if o.freeVariables==nil||o.freeVariables.free==nil { panic("scoped free variables require their retained source owner") }
    return o.freeVariables.free.ApplyIn(s,n)
}

func (t *TypeInfoImpl) ScopedFreeDeclaredIn(s *sourcebase.AttributeScope,n ast.PNode) []ast.PIdnNode {
    return t.ScopedFreeDeclaredSourceIn(s,n).Values()
}
func (t *TypeInfoImpl) ScopedFreeDeclaredSourceIn(s *sourcebase.AttributeScope,n ast.PNode) util.SourceWriterEffectVector[ast.PIdnNode] {
    if s==nil { panic("scoped free declarations require their actual request scope") }
    o:=t.requireScopedOwner()
    if o.freeVariables==nil||o.freeVariables.declared==nil { panic("scoped free declarations require their retained source owner") }
    return o.freeVariables.declared.ApplyIn(s,n)
}

func (t *TypeInfoImpl) ScopedFreeModifiedIn(s *sourcebase.AttributeScope,n ast.PNode) []ast.PIdnNode {
    return t.ScopedFreeModifiedSourceIn(s,n).Values()
}
func (t *TypeInfoImpl) ScopedFreeModifiedSourceIn(s *sourcebase.AttributeScope,n ast.PNode) util.SourceWriterEffectVector[ast.PIdnNode] {
    if s==nil { panic("scoped free modifications require their actual request scope") }
    o:=t.requireScopedOwner()
    if o.freeVariables==nil||o.freeVariables.modified==nil { panic("scoped free modifications require their retained source owner") }
    return o.freeVariables.modified.ApplyIn(s,n)
}
