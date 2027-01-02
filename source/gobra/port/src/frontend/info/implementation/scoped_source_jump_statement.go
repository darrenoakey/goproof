// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// StmtTyping.scala313–352 actual unsupported goto and break/continue.
// Enclosing.scala32–51 same retained enclosingLoopUntilOutline owner.
// Scala 2.13.18 Predef.??? and NotImplementedError default message
// verified against official Apache-2.0 source (facts, no copied body).
package implementation
import(
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/rt"
)
type scopedJumpStatement struct{
    enclosing *scopedEnclosingSlice
    critical *sourcebase.ScopedCachedAttribute[ast.PNode,bool]
}
func newScopedJumpStatement(enclosing *scopedEnclosingSlice,critical *sourcebase.ScopedCachedAttribute[ast.PNode,bool])*scopedJumpStatement{
    // No duplicate loop/critical attribute. Actual source use shares
    // the existing enclosing and critical producers in this owner.
    return &scopedJumpStatement{enclosing:enclosing,critical:critical}
}
func(j *scopedJumpStatement)localIn(s *sourcebase.AttributeScope,n ast.PActualStatement)([]sourcebase.Message,bool){
    switch x:=n.(type){
    case *ast.PGoto:
        // Actual original ??? is NotImplementedError, not generic
        // diagnostic, successful jump, or unsupported native fallback.
        panic(rt.NewNotImplementedError("an implementation is missing"))
    case *ast.PBreak:
        return j.jumpIn(s,x,x.Label,"break"),true
    case *ast.PContinue:
        return j.jumpIn(s,x,x.Label,"continue"),true
    default:return nil,false
    }
}
func(j *scopedJumpStatement)jumpIn(s *sourcebase.AttributeScope,n ast.PActualStatement,label ast.SourceAstOption[*ast.PLabelUse],kind string)[]sourcebase.Message{
    // Actual strict critical diagnostic before label match and loop query.
    out:=sourceGhostError(n,kind+" is not allowed inside a critical region.",j.critical.ApplyIn(s,n))
    var result loopOrOutline
    if label.IsEmpty(){
        result=j.enclosing.loop.ApplyIn(s,n)
        if result.Loop!=nil{return sourceGhostMessageConcat(out,sourceGhostEmptyMessages()).values()}
        text:=kind+" must be inside a loop."
        if result.Outline!=nil{text=kind+" must be inside of a loop without an outline statement in between."}
        return sourceGhostMessageConcat(out,sourceGhostError(n,text,true)).values()
    }
    result=j.enclosing.enclosingLabeledLoopValueIn(s,label.Get(),n)
    if result.Loop!=nil{return sourceGhostMessageConcat(out,sourceGhostEmptyMessages()).values()}
    text:=kind+" label must point to an outer labeled loop."
    if result.Outline!=nil{text=kind+" label must point to an outer labeled loop without an outline statement in between."}
    return sourceGhostMessageConcat(out,sourceGhostError(n,text,true)).values()
}
