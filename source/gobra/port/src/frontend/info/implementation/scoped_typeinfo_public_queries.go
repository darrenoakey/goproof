// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// TypeInfoImpl.scala:78-91; TypeTyping.scala:199; GhostTypeTyping.scala:67.
// The ordinary public type-query family projected onto an existing request.
// Dormant until the complete scoped owner and request consumer are bound.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

// This private view belongs to the synchronous operation which supplied
// scope. It must not be retained by a published TypeInfo or foreign symbol.
// Each actual query executes on the one owning retained attribute graph.
type scopedTypeQueryView struct {
    owner *scopedLocalTypingOwner
    scope *sourcebase.AttributeScope
}

func (t *TypeInfoImpl) scopedTypeQueriesIn(s *sourcebase.AttributeScope) scopedTypeQueryView {
    if s == nil {
        panic("scoped type queries require the calling request scope")
    }
    return scopedTypeQueryView{owner:t.requireScopedOwner(),scope:s}
}

func (q scopedTypeQueryView) TypOfExpr(expr ast.PExpression) st.Type {
    return q.owner.ExprTypeIn(q.scope, expr)
}

func (q scopedTypeQueryView) TypOfExprOrType(expr ast.PExpressionOrType) st.Type {
    return q.owner.ambiguity.ExprOrTypeTypeIn(q.scope, expr)
}

func (q scopedTypeQueryView) TypOfMisc(misc ast.PMisc) st.Type {
    return q.owner.MiscTypeIn(q.scope, misc)
}

func (q scopedTypeQueryView) SymbType(typ ast.PType) st.Type {
    return q.owner.SymbTypeIn(q.scope, typ)
}

func (q scopedTypeQueryView) DeclaredSymbType(decl ast.PTypeDecl) *st.DeclaredT {
    return q.owner.DeclaredSymbTypeIn(q.scope, decl)
}

func (q scopedTypeQueryView) TypOfId(id ast.PIdnNode) st.Type {
    return q.owner.IdTypeIn(q.scope, id)
}

func (q scopedTypeQueryView) InterfaceSymbType(decl *ast.PInterfaceType) *st.InterfaceT {
    return q.owner.InterfaceSymbTypeIn(q.scope, decl)
}

func (q scopedTypeQueryView) AdtClauseSymbType(decl *ast.PAdtClause) *st.AdtClauseT {
    return q.owner.AdtClauseSymbTypeIn(q.scope, decl)
}
