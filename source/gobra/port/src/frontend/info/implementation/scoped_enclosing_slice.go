// Source: Enclosing.scala:32-51,72-73, Kiama Decorators.scala:47-64.
// Dormant owner prerequisite; publication/consumers are separate.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
)

// scopedEnclosingSlice owns two real enclosing attributes from Enclosing.scala.
// The concrete tree relation accessor is retained without forcing its
// lazy initialization; every actual query uses the same source owner.
type scopedEnclosingSlice struct {
    parent scopedNodeRelation
    function *sourcebase.ScopedCachedAttribute[ast.PNode, enclosingOption[*ast.PFunctionDecl]]
    loop *sourcebase.ScopedCachedAttribute[ast.PNode, loopOrOutline]
}

type enclosingOption[V any] struct {
    value V
    present bool
}

func newScopedEnclosingSlice(parent scopedNodeRelation) *scopedEnclosingSlice {
    return &scopedEnclosingSlice{
        parent: parent,
        function: scopedEnclosingDown(parent, "tryEnclosingFunction", enclosingOption[*ast.PFunctionDecl]{},
            func(_ *sourcebase.AttributeScope, n ast.PNode) (enclosingOption[*ast.PFunctionDecl], bool) {
                f, ok := n.(*ast.PFunctionDecl)
                return enclosingOption[*ast.PFunctionDecl]{value:f, present:ok}, ok
            }),
        loop: scopedEnclosingDown(parent, "enclosingLoopUntilOutline", loopOrOutline{OutlineNil:true},
            func(_ *sourcebase.AttributeScope, n ast.PNode) (loopOrOutline, bool) {
                switch k := n.(type) {
                case *ast.POutline:
                    return loopOrOutline{Outline:k}, true
                case ast.PGeneralForStmt:
                    return loopOrOutline{Loop:k}, true
                default:
                    return loopOrOutline{}, false
                }
            }),
    }
}

func scopedEnclosingDown[U any](parent scopedNodeRelation, name string, atRoot U,
    local func(*sourcebase.AttributeScope, ast.PNode) (U, bool),
) *sourcebase.ScopedCachedAttribute[ast.PNode, U] {
    a := &sourcebase.ScopedCachedAttribute[ast.PNode, U]{
        Name: name, Node: func(n ast.PNode) *sourcebase.AttributeNode { return n.AttributeNode() },
    }
    a.Compute = func(s *sourcebase.AttributeScope, n ast.PNode) U {
        if v, ok := local(s, n); ok {
            return v
        }
        if p := parent.Apply(n); len(p) == 1 {
            return a.ApplyIn(s, p[0]) // same scope, potentially another node
        }
        return atRoot
    }
    return a
}

func (e *scopedEnclosingSlice) TryEnclosingFunctionIn(s *sourcebase.AttributeScope, n ast.PNode) (*ast.PFunctionDecl, bool) {
    r := e.function.ApplyIn(s, n)
    return r.value, r.present
}

// The source internal Either preserves the nearest outline on Left(Some),
// and only a unique parent matches Kiama's parent(p) extractor. On a label
// mismatch, the second source parent extractor is evaluated again before
// recursing; no first-parent fallback is valid for multiple parents.
func (e *scopedEnclosingSlice) enclosingLabeledLoopValueIn(s *sourcebase.AttributeScope, label *ast.PLabelUse,
    n ast.PNode,
) loopOrOutline {
    r := e.loop.ApplyIn(s, n)
    if r.Loop == nil {
        return r
    }
    if p := e.parent.Apply(r.Loop); len(p) == 1 {
        if l, ok := p[0].(*ast.PLabeledStmt); ok && l.Label.Name == label.Name {
            return r
        }
    }
    if p := e.parent.Apply(r.Loop); len(p) == 1 {
        return e.enclosingLabeledLoopValueIn(s, label, p[0])
    }
    return loopOrOutline{OutlineNil:true}
}

// TypeInfoImpl's public projections use Either.toOption, discarding either
// Left form without converting it into a loop or a successful match.
func (e *scopedEnclosingSlice) EnclosingLabeledLoopIn(s *sourcebase.AttributeScope, label *ast.PLabelUse,
    n ast.PNode,
) (ast.PGeneralForStmt, bool) {
    r:=e.enclosingLabeledLoopValueIn(s,label,n)
    return r.Loop,r.Loop!=nil
}

func (e *scopedEnclosingSlice) EnclosingLoopIn(s *sourcebase.AttributeScope,n ast.PNode) (ast.PGeneralForStmt,bool) {
    r:=e.loop.ApplyIn(s,n)
    return r.Loop,r.Loop!=nil
}
