// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// TypeInfoImpl.scala:101-103; Enclosing.scala:32-51. Dormant source
// query bindings for the actual Desugar loop target lookup.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
)

// Both queries use the same retained source enclosingLoopUntilOutline
// attribute on the concrete owner. The original TypeInfo projections use
// Either.toOption, and do not attribute across an outline as a loop.
func (t *TypeInfoImpl) ScopedEnclosingLoopNodeIn(s *sourcebase.AttributeScope,n ast.PNode) (ast.PGeneralForStmt,bool) {
    if s==nil { panic("scoped enclosing loop requires its actual request scope") }
    o:=t.requireScopedOwner()
    if o.enclosingSlice==nil||o.enclosingSlice.loop==nil { panic("scoped enclosing loop requires its retained source owner") }
    return o.enclosingSlice.EnclosingLoopIn(s,n)
}

func (t *TypeInfoImpl) ScopedEnclosingLabeledLoopNodeIn(s *sourcebase.AttributeScope,label *ast.PLabelUse,n ast.PNode) (ast.PGeneralForStmt,bool) {
    if s==nil { panic("scoped enclosing labeled loop requires its actual request scope") }
    o:=t.requireScopedOwner()
    if o.enclosingSlice==nil||o.enclosingSlice.loop==nil { panic("scoped enclosing labeled loop requires its retained source owner") }
    return o.enclosingSlice.EnclosingLabeledLoopIn(s,label,n)
}
