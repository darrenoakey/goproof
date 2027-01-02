// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// typing/MemberTyping.scala:23-43, typing/ghost/GhostMemberTyping.scala:66-185,
// property/UnderlyingType.scala:207-211.
package implementation

import (
    "fmt"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/frontend/info/implementation/property"
)

// These are the ordinary PMember local rules, not independent safety roots.
// Their owning Member attribute must first run the ordinary child gate;
// it sees PFunctionSpec, PBlock and other children via their actual owners.
func (o *scopedLocalTypingOwner) wellDefOrdinaryFunctionIn(s *sourcebase.AttributeScope,n *ast.PFunctionDecl) []sourcebase.Message {
    out := scopedOrdinaryMemberVariadicDiagnostics(n.Args)
    out = scopedAppendMessages(out,o.ordinaryPureFunctionOrMethodIn(s,n,n.Spec,n.Result,n.Args))
    out = scopedAppendMessages(out,o.ordinaryInitAndMainDiagnosticsIn(s,n))
    out = scopedAppendMessages(out,o.ordinaryGhostTerminationIn(s,n,n.Spec))
    return scopedAppendMessages(out,o.ordinaryAtomicFunctionOrMethodIn(s,n,n.Spec))
}

func (o *scopedLocalTypingOwner) wellDefOrdinaryMethodIn(s *sourcebase.AttributeScope,n *ast.PMethodDecl) []sourcebase.Message {
    out := scopedOrdinaryMemberVariadicDiagnostics(n.Args)
    t := o.MiscTypeIn(s,n.Receiver)
    out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(n,sourceReceiverTypeResult(t)).values())
    out = scopedAppendMessages(out,o.ordinaryPureFunctionOrMethodIn(s,n,n.Spec,n.Result,n.Args))
    out = scopedAppendMessages(out,o.ordinaryGhostTerminationIn(s,n,n.Spec))
    return scopedAppendMessages(out,o.ordinaryAtomicFunctionOrMethodIn(s,n,n.Spec))
}

func scopedOrdinaryReceiverType(t st.Type) bool {
    if p, isPointer := t.(st.PointerT); isPointer { t = p.Elem() }
    _, declared := t.(*st.DeclaredT)
    return declared
}

func (o *scopedLocalTypingOwner) ordinaryPureFunctionOrMethodIn(s *sourcebase.AttributeScope,n ast.PWithBody,spec *ast.PFunctionSpec,result *ast.PResult,args ast.SourceParameterVector) []sourcebase.Message {
    if !spec.IsPure { return sourcebase.NoMessages() }
    out := o.methodTermination.PureMemberIn(s,n,spec,result,args)
    out = scopedAppendMessages(out,o.singlePureReturnIn(s,n))
    return scopedAppendMessages(out,sourceGhostError(n,
        "Pure functions and methods cannot open package invariants,and thus, they must not be annotated with 'mayInit'.",spec.MayBeUsedInInit).values())
}

func (o *scopedLocalTypingOwner) ordinaryGhostTerminationIn(s *sourcebase.AttributeScope,n ast.PMember,spec *ast.PFunctionSpec) []sourcebase.Message {
    // isEnclosingGhost is evaluated first even for a pure member.
    if o.def.EnclosingGhostIn(s,n) && !spec.IsPure {
        return scopedGuaranteedTermination(n,spec.TerminationMeasures,"Ghost functions and methods must terminate")
    }
    return sourcebase.NoMessages()
}

func (o *scopedLocalTypingOwner) ordinaryAtomicFunctionOrMethodIn(s *sourcebase.AttributeScope,n ast.PWithBody,spec *ast.PFunctionSpec) []sourcebase.Message {
    body := n.GetBody()
    out := sourceGhostError(n,
        "Gobra does not support proving that implementations are atomic. Thus, atomic members cannot contain a body.",spec.IsAtomic && body.IsDefined()).values()
    ghost := o.def.EnclosingGhostIn(s,n)
    out = scopedAppendMessages(out,sourceGhostError(n,"Ghost members cannot be marked as atomic.",spec.IsAtomic && ghost).values())
    if spec.IsAtomic {
        out = scopedAppendMessages(out,scopedGuaranteedTermination(n,spec.TerminationMeasures,"Atomic members must be guaranteed to terminate on every call"))
    }
    return out
}


// Original UnderlyingType.scala207–211 isReceiverType is a binary
// Property: DeclaredT first, then PointerT with its one element demand.
func sourceReceiverTypeResult(t st.Type)property.ScopedSourcePropertyResult{
    holds:=false
    switch x:=t.(type){
    case *st.DeclaredT:holds=true
    case st.PointerT:_,holds=x.Elem().(*st.DeclaredT)
    }
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not not a receiver type",t)},!holds)
}
