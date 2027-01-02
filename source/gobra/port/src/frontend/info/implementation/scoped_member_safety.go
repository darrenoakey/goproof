// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// MemberTyping.scala:18-75; BaseTyping.scala:84-105.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// The actual ordinary implementation-proof and independent ghost-member
// callbacks are required before the resulting cache can be attached to a
// production owner. No default, nil adapter, or legacy path exists here.
func newScopedCompleteMemberSafety(o *scopedLocalTypingOwner,
    implementationProof sourcebase.ScopedEval[*ast.PImplementationProof,[]sourcebase.Message],
    ghostMember sourcebase.ScopedEval[ast.PGhostMember,[]sourcebase.Message],
) ScopedWellDefinedness[ast.PMember] {
    if implementationProof==nil || ghostMember==nil { util.Violation("incomplete MemberTyping constructor") }
    return ScopedWellDef("wellDefMember",func(s *sourcebase.AttributeScope,n ast.PMember) bool {
        return o.children.visitChildren(s,n)
    },func(s *sourcebase.AttributeScope,n ast.PMember) []sourcebase.Message {
        switch x := n.(type) {
        case *ast.PFunctionDecl: return o.wellDefOrdinaryFunctionIn(s,x)
        case *ast.PMethodDecl: return o.wellDefOrdinaryMethodIn(s,x)
        case *ast.PConstDecl:
            var out []sourcebase.Message
            for _, spec := range x.Specs.Values() { out = scopedAppendMessages(out,o.wellDefOrdinaryConstSpecIn(s,spec)) }
            return out
        case *ast.PVarDecl: return o.wellDefOrdinaryMemberVarIn(s,x)
        case ast.PActualStatement: return o.stmtWellDef.OutIn(s,x)
        case *ast.PImplementationProof: return implementationProof(s,x)
        case ast.PGhostMember: return ghostMember(s,x)
        default: util.Violation("unmatched member"); return nil
        }
    })
}
