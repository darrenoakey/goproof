// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// TypeInfoImpl.scala:93-99; Enclosing.scala:25-30,75-76,91-92,307-320.
// Actual retained owner queries required by Desugar.scala. These methods
// are not a public TypeInfo facade or a scoped Desugar entrypoint.
package implementation

import (
    "slices"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// Call on the synchronous lowering operation's existing scope, not a fresh
// scope for each query. Use the actual enclosingScope retained by the
// capture/lexical owner: the source encloses the resolved entity's rep for
// Regular entities, otherwise the original identifier itself.
func (t *TypeInfoImpl) ScopedScopeIn(s *sourcebase.AttributeScope,n ast.PIdnNode) ast.PScope {
    if s==nil { panic("scoped enclosing scope requires its actual request scope") }
    o:=t.requireScopedOwner()
    if o.capture==nil||o.capture.scope==nil { panic("scoped enclosing scope requires its retained source owner") }
    var subject ast.PNode=n
    if regular,ok:=o.EntityIn(s,n).(st.Regular);ok { subject=regular.Rep() }
    return o.capture.scope.ApplyIn(s,subject)
}

// Both queries are source Enclosing attributes already allocated on the
// concrete owner for MayInit and consumed by Stats. Preserve that one
// attribute identity rather than allocating a second lowering cache.
func (t *TypeInfoImpl) ScopedCodeRootIn(s *sourcebase.AttributeScope,n ast.PNode) ast.PCodeRootWithScope {
    if s==nil { panic("scoped code root requires its actual request scope") }
    o:=t.requireScopedOwner()
    if o.mayInit==nil||o.mayInit.codeRoot==nil { panic("scoped code root requires its retained source owner") }
    return o.mayInit.codeRoot.ApplyIn(s,n)
}

func (t *TypeInfoImpl) ScopedEnclosingFunctionOrMethodIn(s *sourcebase.AttributeScope,n ast.PNode) (ast.PFunctionOrMethodDecl,bool) {
    if s==nil { panic("scoped enclosing function or method requires its actual request scope") }
    o:=t.requireScopedOwner()
    if o.mayInit==nil||o.mayInit.functionOrMethod==nil { panic("scoped enclosing function or method requires its retained source owner") }
    result:=o.mayInit.functionOrMethod.ApplyIn(s,n)
    return result.Value,result.Defined
}

// Direct actual cached Vector occurrence for selected closure lowering.
// Existing native forwarder remains a defensive projection of this owner.
func (t *TypeInfoImpl) ScopedCapturedLocalVariablesSourceIn(s *sourcebase.AttributeScope,n *ast.PClosureDecl) util.SourceWriterEffectVector[ast.PIdnNode]{
    if s==nil{panic("scoped captured variables require their actual request scope")}
    o:=t.requireScopedOwner()
    if o.capture==nil||o.capture.captured==nil{panic("scoped captured variables require their retained source owner")}
    return o.capture.CapturedSourceIn(s,n)
}

func (t *TypeInfoImpl) ScopedCapturedLocalVariablesIn(s *sourcebase.AttributeScope,n *ast.PClosureDecl) []ast.PIdnNode {
    if s==nil { panic("scoped captured variables require their actual request scope") }
    o:=t.requireScopedOwner()
    if o.capture==nil||o.capture.captured==nil { panic("scoped captured variables require their retained source owner") }
    // Source returns an immutable Vector. Preserve the actual captured
    // identifier occurrences and their order, but not mutable slice storage
    // from the retained attribute memo. The underlying contained relation
    // parity remains a separate source prerequisite, not certified here.
    return slices.Clone(o.capture.CapturedIn(s,n))
}
