// Isolated source-only adapter for IDTyping.scala's wellDefLabel dispatch.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

// Constructor passes the same scope through the caller's migrated child
// validity traversal; passing an unscoped traversal here is not permitted.
func scopedLabelWellDef(label sourcebase.ScopedEval[ast.PLabelNode,st.Entity],
    childrenWellDefined sourcebase.ScopedEval[ast.PNode,bool],
) ScopedWellDefinedness[ast.PLabelNode] {
    return ScopedWellDef("wellDefLabel",
        func(s *sourcebase.AttributeScope,n ast.PLabelNode) bool {
            return childrenWellDefined(s,n)
        },
        func(s *sourcebase.AttributeScope,id ast.PLabelNode) []sourcebase.Message {
            switch label(s,id).(type) {
            case *st.UnknownEntity:
                return sourceGhostError(id,"got unknown label "+id.String(),true).values()
            case *st.MultipleEntity:
                return sourceGhostError(id,"got duplicate label "+id.String(),true).values()
            default:
                return sourcebase.NoMessages()
            }
        })
}
