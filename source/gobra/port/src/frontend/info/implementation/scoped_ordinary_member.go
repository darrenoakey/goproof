// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// MemberTyping.scala:48-71,119-end; Assignability.scala:17-22;
// Enclosing.scala:91-92,117-118.
package implementation

import (
    "fmt"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
)

// The caller is the ordinary MemberTyping PVarDecl dispatch, inside the
// Member child-validity gate. Non-global declarations retain WellDefStmt.
func (o *scopedLocalTypingOwner) wellDefOrdinaryMemberVarIn(s *sourcebase.AttributeScope,n *ast.PVarDecl) []sourcebase.Message {
    if _, global := o.mayInit.codeRoot.ApplyIn(s,n).(*ast.PPackage); !global { return o.stmtWellDef.OutIn(s,n) }
    var ids []sourcebase.Message
    for _,id:=range n.Left.Values(){ids=scopedAppendMessages(ids,o.idWellDef.OutIn(s,id))}
    // Original strict ids.flatMap completes before separate wildcard forall.
    special:=true
    for i:=0;i<n.Left.Len();i++{
        if _,wildcard:=n.Left.At(i).(*ast.PWildcard);!wildcard{special=false;break}
    }
    special=special&&property.StrictAssignMode(n.Left.Len(),n.Right.Len())==property.Single&&n.Typ.IsDefined()
    if len(ids)!=0{return ids}
    var out []sourcebase.Message
    for _,e:=range n.Right.Values(){out=scopedAppendMessages(out,o.typeSafety.isExpr.OutIn(s,e))}
    declaration:=o.sourceDeclarationResultIn(s,n.Right,n.Typ,n.Left,!special)
    out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(n,declaration).values())
    return scopedAppendMessages(out,sourceAssignmentPropertyMessages(n,o.programImport.sourceAcyclicGlobalDeclarationIn(s,n)).values())
}

func scopedOrdinaryMemberVariadicDiagnostics(args ast.SourceParameterVector)[]sourcebase.Message{
    out:=sourceGhostEmptyMessages().values()
    // Actual source args.dropRight(1) before the independent flatMap.
    for _,p:=range args.ScopedSourceDropRight(1).Values(){
        label:=fmt.Sprintf("Only the last argument can be variadic, got %v instead",p)
        _,variadic:=p.GetType().(*ast.PVariadicType)
        out=scopedAppendMessages(out,sourceGhostError(p,label,variadic).values())
    }
    return out
}
// GhostMemberTyping.nonVariadicArguments is shared by all pure members,
// predicates and uninterpreted domain functions.
func scopedSourceNonVariadicArguments(args ast.SourceParameterVector)[]sourcebase.Message{
    out:=sourceGhostEmptyMessages().values()
    for _,p:=range args.Values(){
        label:="Pure members cannot have variadic arguments, but got "+p.String()
        _,variadic:=p.GetType().(*ast.PVariadicType)
        out=scopedAppendMessages(out,sourceGhostError(p,label,variadic).values())
    }
    return out
}

// Reusable contiguous middle of the function branch, after pure-body
// checks and before general ghost-member and atomic-member rules.
func (o *scopedLocalTypingOwner) ordinaryInitAndMainDiagnosticsIn(s *sourcebase.AttributeScope,n *ast.PFunctionDecl) []sourcebase.Message {
    out:=sourceGhostEmptyMessages().values()
    if n.Id.GetName()=="init"{
        ghost:=o.def.EnclosingGhostIn(s,n)
        noInOut:=n.Args.Len()==0&&n.Result.Outs.Len()==0
        emptySpec:=!n.Spec.IsPure&&!n.Spec.IsTrusted&&n.Spec.Clauses.Len()==0&&n.Spec.TerminationMeasures.Len()==0
        out=scopedAppendMessages(out,sourceGhostError(n,"Currently, init blocks cannot have specification. Instead, use package postconditions and import preconditions.",!emptySpec).values())
        out=scopedAppendMessages(out,sourceGhostError(n,"func init must have no arguments and no return values",!noInOut).values())
        out=scopedAppendMessages(out,sourceGhostError(n,"func init cannot be ghost",ghost).values())
    }
    // Original independent wellDefIfMain always computes these local
    // vals, including the noInputsAndOutputs guard for non-main functions.
    isMain:=n.Id.GetName()=="main"
    noInOut:=n.Args.Len()==0&&n.Result.Outs.Len()==0
    return scopedAppendMessages(out,sourceGhostError(n,"func main must have no arguments and no return values",isMain&&!noInOut).values())
}
