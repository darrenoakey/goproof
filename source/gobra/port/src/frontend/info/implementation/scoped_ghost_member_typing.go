// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// typing/ghost/GhostMemberTyping.scala:19-59,210-212.
// This is MemberTyping's local ghost arm, not GhostWellDef separation.
package implementation

import (
    "fmt"

    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

func (o *scopedLocalTypingOwner) wellDefGhostMemberIn(s *sourcebase.AttributeScope,n ast.PGhostMember) []sourcebase.Message {
    switch x := n.(type) {
    case *ast.PExplicitGhostMember:
        // The explicit wrapper contributes no local messages. Its actual
        // child still participates in the shared Member child gate and
        // the pinned Errors tree traversal.
        return sourcebase.NoMessages()
    case *ast.PFPredicateDecl:
        var out []sourcebase.Message
        if x.Body.IsDefined() { out=o.AssignableToSpecIn(s,x.Body.Get()) }
        return scopedAppendMessages(out,scopedSourceNonVariadicArguments(x.Args))
    case *ast.PMPredicateDecl:
        var out []sourcebase.Message
        if x.Body.IsDefined() { out=o.AssignableToSpecIn(s,x.Body.Get()) }
        receiver:=o.MiscTypeIn(s,x.Receiver)
        out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,sourceReceiverTypeResult(receiver)).values())
        return scopedAppendMessages(out,scopedSourceNonVariadicArguments(x.Args))
    case *ast.PClosureSpecDecl:
        return o.wellDefClosureMemberSpecIn(s,x)
    default:
        util.Violation("unmatched ghost member")
        return nil // unreachable
    }
}


func (o *scopedLocalTypingOwner) wellDefClosureMemberSpecIn(s *sourcebase.AttributeScope,n *ast.PClosureSpecDecl) []sourcebase.Message {
    spec:=n.Spec
    disallowed:=func(modifier string,cond bool) []sourcebase.Message {
        return sourceGhostError(n,fmt.Sprintf("Closure spec declarations cannot be annotated with '%s'.",modifier),cond).values()
    }
    mods:=disallowed("trusted",spec.IsTrusted)
    mods=scopedAppendMessages(mods,disallowed("opaque",spec.IsOpaque))
    mods=scopedAppendMessages(mods,disallowed("atomic",spec.IsAtomic))
    var pure,termination []sourcebase.Message
    if spec.IsPure {
        pure=o.methodTermination.PureMemberIn(s,n,spec,n.Result,n.Args)
        pure=scopedAppendMessages(pure,sourceGhostError(n,
            "Pure functions and methods cannot open package invariants,and thus, they must not be annotated with 'mayInit'.",spec.MayBeUsedInInit).values())
    }
    if n.IsGhost && !spec.IsPure {
        termination=scopedGuaranteedTermination(n,spec.TerminationMeasures,"Ghost closure specs must terminate")
    }
    // Scala computes local modifier, pure and termination values first,
    // then prepends diagnostics for variadic position.
    out:=scopedOrdinaryMemberVariadicDiagnostics(n.Args)
    out=scopedAppendMessages(out,mods)
    out=scopedAppendMessages(out,pure)
    return scopedAppendMessages(out,termination)
}
