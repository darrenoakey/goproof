// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 Errors.scala;
// Kiama 2.3.0 Messaging.collectMessages and Tree.nodes.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// The producer implements the actual finish-time, whole-context Scala
// Either[Messages, Vector[...]], not an empty or provisional proof list.
type scopedFinishImplementationProofs func(s *sourcebase.AttributeScope) (
    missing SourceMissingProofVector, messages []sourcebase.Message, right bool,
)

type scopedErrorsResult struct {
    errors []sourcebase.Message
    missing SourceMissingProofVector
    // A port coverage issue is outside Scala's semantic diagnostics and
    // must not be rendered as verification success or ordinary rejection.
    unresolved bool
}

type scopedErrors struct {
    result *sourcebase.ScopedOwnerLazy[scopedErrorsResult]
}

func newScopedErrors(o *scopedLocalTypingOwner,tree *sourcebase.Tree[ast.PNode],monitor *sourcebase.AttributeNode,
    member ScopedWellDefinedness[ast.PMember], ghost ScopedWellDefinedness[ast.PNode],
    finish scopedFinishImplementationProofs,
) *scopedErrors {
    if o==nil || tree==nil || monitor==nil || o.programImport==nil || member.store==nil ||
        ghost.store==nil || o.stmtWellDef.store==nil || o.specWellDef.store==nil || finish==nil {
        util.Violation("scoped diagnostics need one complete owner and retained callbacks")
    }
    a:=&scopedErrors{}
    a.result=sourcebase.NewScopedOwnerLazy(monitor,func(s *sourcebase.AttributeScope) scopedErrorsResult {
        var partial []sourcebase.Message
        for _, n := range tree.Nodes() {
            var ordinary []sourcebase.Message
            switch x:=n.(type) {
            case *ast.PProgram: ordinary=o.programImport.program.OutIn(s,x)
            case ast.PImport: ordinary=o.programImport.imp.OutIn(s,x)
            case ast.PMember: ordinary=member.OutIn(s,x)
            case ast.PStatement: ordinary=o.stmtWellDef.OutIn(s,x)
            case ast.PExpressionAndType: ordinary=o.ambiguitySafety.wellDef.OutIn(s,x)
            case ast.PExpression: ordinary=o.exprWellDef.OutIn(s,x)
            case ast.PType: ordinary=o.typeSafety.wellDef.OutIn(s,x)
            case ast.PIdnNode: ordinary=o.idWellDef.OutIn(s,x)
            case ast.PMisc: ordinary=o.miscSafety.wellDef.OutIn(s,x)
            case ast.PSpecification: ordinary=o.specWellDef.OutIn(s,x)
            case ast.PLabelNode: ordinary=o.labelWellDef.OutIn(s,x)
            }
            separated:=ghost.OutIn(s,n)
            partial=scopedAppendMessages(partial,ordinary)
            partial=scopedAppendMessages(partial,separated)
        }

        // This is the Errors memo's active synchronous evidence frame, not
        // the package-wide unresolved recorder or another request's history.
        // Foreign descendant memo results replay their own causal evidence.
        if s.ScopedOperationHasTechnicalEvidence() {
            return scopedErrorsResult{errors:partial,unresolved:true}
        }
        if len(partial)>0 { return scopedErrorsResult{errors:partial,missing:sourceMissingProofMapped(nil)} }
        missing,messages,right:=finish(s)
        if s.ScopedOperationHasTechnicalEvidence() {
            return scopedErrorsResult{unresolved:true}
        }
        if !right { return scopedErrorsResult{errors:messages,missing:sourceMissingProofMapped(nil)} }
        return scopedErrorsResult{missing:missing}
    })
    return a
}

func (a *scopedErrors) ResultIn(s *sourcebase.AttributeScope) scopedErrorsResult {
    return a.result.ValueIn(s)
}
