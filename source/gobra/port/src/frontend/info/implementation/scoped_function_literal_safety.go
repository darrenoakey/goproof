// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ExprTyping.scala:243-247, Enclosing.scala:123-124, MemberTyping.scala:113-116,
// GhostMemberTyping.scala:77-78,112-132,177-203.
package implementation

import (
    "strings"
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/rt"
)

func (t *scopedExprSafety) functionLitIn(s *sourcebase.AttributeScope,lit *ast.PFunctionLit) []sourcebase.Message {
    o:=t.owner
    d:=lit.Decl
    var out []sourcebase.Message
    for _,id:=range o.capture.CapturedIn(s,d) {
        e:=t.enclosingExpr.ApplyIn(s,id)
        if !e.Defined{panic(rt.NewNoSuchElementException("None.get"))}
        out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(id,o.addressability.sourceAddressableResultIn(s,e.Value)).values())
    }
    out=scopedAppendMessages(out,scopedOrdinaryMemberVariadicDiagnostics(lit.RetainedArgs()))
    if lit.Id.IsDefined() { out=scopedAppendMessages(out,o.idWellDef.OutIn(s,lit.Id.Get())) }
    out=scopedAppendMessages(out,sourceGhostError(lit,"Opaque function literals are not yet supported.",lit.GetSpec().IsOpaque).values())
    if lit.GetSpec().IsPure {
        out=scopedAppendMessages(out,o.methodTermination.PureMemberIn(s,d,d.Spec,d.Result,d.Args))
        out=scopedAppendMessages(out,o.singlePureReturnIn(s,d))
        out=scopedAppendMessages(out,sourceGhostError(lit,
            "Pure functions and methods cannot open package invariants,and thus, they must not be annotated with 'mayInit'.",
            lit.GetSpec().MayBeUsedInInit).values())
    }
    return out
}

func (o *scopedLocalTypingOwner) singlePureReturnIn(s *sourcebase.AttributeScope,member ast.PWithBody) []sourcebase.Message {
    b:=member.GetBody()
    if !b.IsDefined() { return sourcebase.NoMessages() }
    // The concrete Go product encodes Scala's only valid Some shape.
    block:=b.Get().Second()
    stmts:=block.NonEmptyStmts()
    if stmts.Len()==1 {
        if r,ok:=stmts.At(0).(*ast.PReturn); ok && r.Exps.Len()==1 {
            return o.IsPureExprIn(s,r.Exps.At(0))
        }
    }
    repr:=make([]string,stmts.Len())
    for i,stmt:=range stmts.Values(){repr[i]=stmt.String()}
    return sourceGhostError(block,"For now, the body of a pure block is expected to be a single return with a pure expression, got Vector("+strings.Join(repr,", ")+") instead",true).values()
}
