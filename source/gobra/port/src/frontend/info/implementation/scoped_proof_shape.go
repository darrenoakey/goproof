// Source: StmtTyping.scala:467-572 and MiscTyping.scala:69-109
// at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    "strings"
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/util"
)
func scopedStmtVector(stmts []ast.PStatement) string {
    vals:=make([]string,len(stmts))
    for i,v:=range stmts{vals[i]=v.String()}
    return "Vector("+strings.Join(vals,", ")+")"
}
func scopedProofName(name string)*ast.PNamedOperand{
    return ast.NewPNamedOperand(ast.Init(&ast.PIdnUse{Name:name}))
}
// Actual get expectedReceiverOpt first, then strict expectedArgs flatMap;
// the genuine shared selected source shape functions are the same ones
// used by closure implementation proofs in StmtTyping.scala.
func scopedImplementationProofShape(n *ast.PMethodImplementationProof)(property.ScopedSourcePropertyResult,bool){
    failed:=func(reason string)(property.ScopedSourcePropertyResult,bool){return property.ScopedSourceFailedProp(func()string{return reason},true),true}
    body:=n.Body
    if body.IsEmpty(){return failed("A method in an implementation proof must not be abstract")}
    block:=body.Get().Second()
    var receiver ast.SourceAstOption[*ast.PNamedOperand]
    switch p:=n.Receiver.(type){
    case *ast.PNamedParameter:receiver=ast.NewSourceAstSome(scopedProofName(p.Id.Name))
    case *ast.PUnnamedParameter:receiver=ast.NewSourceAstNone[*ast.PNamedOperand]()
    case *ast.PExplicitGhostParameter:
        switch a:=p.Actual.(type){
        case *ast.PNamedParameter:receiver=ast.NewSourceAstSome(scopedProofName(a.Id.Name))
        case *ast.PUnnamedParameter:receiver=ast.NewSourceAstNone[*ast.PNamedOperand]()
        default:panic(scopedReceiverCollectionUnavailable{stage:"actual method proof explicit receiver pattern"})
        }
    default:panic(scopedReceiverCollectionUnavailable{stage:"actual method proof receiver pattern"})
    }
    var operands []ast.PExpression
    for _,param:=range n.Args.Values(){
        var expected ast.SourceAstOption[*ast.PNamedOperand]
        switch p:=param.(type){
        case *ast.PNamedParameter:expected=ast.NewSourceAstSome(scopedProofName(p.Id.Name))
        case *ast.PExplicitGhostParameter:
            if a,ok:=p.Actual.(*ast.PNamedParameter);ok{expected=ast.NewSourceAstSome(scopedProofName(a.Id.Name))}else{expected=ast.NewSourceAstNone[*ast.PNamedOperand]()}
        default:expected=ast.NewSourceAstNone[*ast.PNamedOperand]()
        }
        if !expected.IsEmpty(){operands=append(operands,expected.Get())}
    }
    args:=ast.NewSourceInvokeArgsVectorFromMapped(operands)
    if receiver.IsEmpty()||args.Len()!=n.Args.Len(){return failed("Receiver and arguments must be named so that they can be used in a call")}
    // Actual receiver.getOrElse(violation), then fresh PDot/PInvoke with
    // existing n.id and the retained expected args and canonical None.
    if receiver.IsEmpty(){util.Violation("")}
    dot:=ast.NewPDot(receiver.Get(),n.Id)
    invoke:=ast.NewPInvoke(dot,args,ast.NewSourceAstNone[*ast.PClosureSpecInstance](),false)
    matches:=func(call *ast.PInvoke)(bool,bool){return ast.ScopedAstExactProductEqual(call,invoke)}
    if n.IsPure{
        stmts:=block.NonEmptyStmts()
        if stmts.Len()==1{
            if ret,ok:=stmts.At(0).(*ast.PReturn);ok&&ret.Exps.Len()==1{
                return scopedClosurePureShape(ret.Exps.At(0),matches,invoke.String())
            }
        }
        return property.ScopedSourceSuccessProp(),true
    }
    return scopedClosureImpureShape(block,matches,invoke.String(),n.Result)
}
