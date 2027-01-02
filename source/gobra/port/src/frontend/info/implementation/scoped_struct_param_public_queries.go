// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: TypeInfoImpl.scala:148-152, Enclosing.scala:126-127,
// GhostTyping.scala:259-260 at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// The original public classifier queries the retained parameter attribute,
// whose scoped implementation also preserves the source safety guard.
func (q scopedTypeQueryView) IsParamGhost(n ast.PParameter) bool {
    return q.owner.requireGhostOwner().locations.ParamIn(q.scope,n)
}

// Source enclosingStruct(n).map: do not typecheck when there is no struct.
// With Some, evaluate symbType exactly once using this same request scope.
// Return the original cached StructT, not a constructed approximation.
func (q scopedTypeQueryView) Struct(n ast.PNode) (*st.StructT,bool) {
    r:=q.owner.mayInit.enclosingStruct.ApplyIn(q.scope,n)
    if !r.Defined { return nil,false }
    t:=q.owner.SymbTypeIn(q.scope,r.Value)
    if structType,ok:=t.(*st.StructT);ok { return structType,true }
    util.Violation("expected struct type, but got "+typeIdentityRender(t))
    return nil,false
}

func (t *TypeInfoImpl) ScopedStructIn(s *sourcebase.AttributeScope,n ast.PNode) (*st.StructT,bool) {
    return t.scopedTypeQueriesIn(s).Struct(n)
}
