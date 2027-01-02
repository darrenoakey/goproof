// Source-only candidate: BaseTyping.scala child validation and valid-type routing.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// Every callback reaches the existing owner's corresponding scoped memo.
type scopedChildValidity struct {
    child scopedNodeRelation
    stmt sourcebase.ScopedEval[ast.PStatement,bool]
    exprAndType sourcebase.ScopedEval[ast.PExpressionAndType,bool]
    expr sourcebase.ScopedEval[ast.PExpression,bool]
    typ sourcebase.ScopedEval[ast.PType,bool]
    id sourcebase.ScopedEval[ast.PIdnNode,bool]
    label sourcebase.ScopedEval[ast.PLabelNode,bool]
    misc sourcebase.ScopedEval[ast.PMisc,bool]
    spec sourcebase.ScopedEval[ast.PSpecification,bool]
    isDef sourcebase.ScopedEval[*ast.PIdnUnk,bool]
}

func (v *scopedChildValidity) visitChildren(s *sourcebase.AttributeScope,n ast.PNode) bool {
    for _, child := range v.child.Apply(n) {
        switch x := child.(type) {
        case *ast.PDomainAxiom,*ast.PMethodSig,*ast.PMPredicateSig,*ast.PIdnDef:
            continue
        case *ast.PIdnUnk:
            if v.isDef(s,x) { continue }
        }
        if !v.isWellDefinedIn(s,child) { return false }
    }
    return true
}

func (v *scopedChildValidity) isWellDefinedIn(s *sourcebase.AttributeScope,n ast.PNode) bool {
    switch x := n.(type) {
    case ast.PStatement: return v.stmt(s,x)
    case ast.PExpressionAndType: return v.exprAndType(s,x)
    case ast.PExpression: return v.expr(s,x)
    case ast.PType: return v.typ(s,x)
    case ast.PIdnNode: return v.id(s,x)
    case ast.PLabelNode: return v.label(s,x)
    case ast.PMisc: return v.misc(s,x)
    case ast.PSpecification: return v.spec(s,x)
    default: return v.visitChildren(s,n)
    }
}

// Literal types are a closed pinned branch: children checked with the
// real tree walk, then no local messages. Other forms require their
// real scope-taking actual and ghost checks.
func newScopedTypeWellDef(v *scopedChildValidity,
    actual sourcebase.ScopedEval[ast.PActualType,[]sourcebase.Message],
    ghost sourcebase.ScopedEval[ast.PGhostType,[]sourcebase.Message],
) ScopedWellDefinedness[ast.PType] {
    return ScopedWellDef("wellDefType",
        func(s *sourcebase.AttributeScope,n ast.PType) bool { return v.visitChildren(s,n) },
        func(s *sourcebase.AttributeScope,n ast.PType) []sourcebase.Message {
            switch t := n.(type) {
            case ast.PActualType:
                switch t.(type) {
                case *ast.PBoolType,ast.PIntegerType,ast.PFloatType,*ast.PStringType:
                    return sourcebase.NoMessages()
                }
                return actual(s,t)
            case ast.PGhostType:
                return ghost(s,t)
            default:
                util.Violation(fmt.Sprintf("unmatched type %v",n))
                return nil
            }
        })
}
