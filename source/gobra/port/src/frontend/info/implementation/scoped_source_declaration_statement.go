// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual StmtTyping.scala27–55 local PConstDecl/PVarDecl/PTypeDecl
// producer used by the existing scopedReadyStmtRules composition.
package implementation
import(
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
)
type scopedDeclarationStatement struct{o *scopedLocalTypingOwner}
func newScopedDeclarationStatement(o *scopedLocalTypingOwner,_ *sourcebase.Decorators[ast.PNode])*scopedDeclarationStatement{
    // No second attribute owner. Original statements use the existing
    // enclosingCodeRoot, isEnclosingMayInit, child and type attributes.
    return &scopedDeclarationStatement{o:o}
}
func(d *scopedDeclarationStatement)localIn(s *sourcebase.AttributeScope,n ast.PActualStatement)([]sourcebase.Message,bool){
    o:=d.o
    switch x:=n.(type){
    case *ast.PConstDecl:
        var out []sourcebase.Message
        for i:=0;i<x.Specs.Len();i++{
            v:=x.Specs.At(i)
            mayInit:=o.mayInit.MayInitIn(s,v)
            for j:=0;j<v.Right.Len();j++{out=scopedAppendMessages(out,o.typeSafety.isExpr.OutIn(s,v.Right.At(j)))}
            result:=o.sourceDeclarationResultIn(s,v.Right,v.Typ,v.Left,mayInit)
            out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(v,result).values())
        }
        return out,true
    case *ast.PVarDecl:
        // Original global predicate reads the shared enclosingCodeRoot.
        if _,global:=o.mayInit.codeRoot.ApplyIn(s,x).(*ast.PPackage);global{return sourcebase.NoMessages(),true}
        mayInit:=o.mayInit.MayInitIn(s,x)
        var out []sourcebase.Message
        for i:=0;i<x.Right.Len();i++{out=scopedAppendMessages(out,o.typeSafety.isExpr.OutIn(s,x.Right.At(i)))}
        result:=o.sourceDeclarationResultIn(s,x.Right,x.Typ,x.Left,mayInit)
        return scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,result).values()),true
    case ast.PTypeDecl:
        out:=o.typeSafety.isType.OutIn(s,x.GetRight())
        // Source right match after actual child type validity. Strict
        // interface methods checks complete before cyclicInterfaceDef.
        switch rhs:=x.GetRight().(type){
        case *ast.PStructType:
            label:="invalid recursive type "+x.GetLeft().Name
            cyclic:=o.complexTypes.sourceCyclicStructIn(s,rhs,ast.NewSourceAstSome(x.GetLeft()))
            out=scopedAppendMessages(out,sourceGhostError(x,label,cyclic).values())
        case *ast.PInterfaceType:
            methods:=rhs.MethSpecs
            for i:=0;i<methods.Len();i++{
                m:=methods.At(i)
                out=scopedAppendMessages(out,sourceGhostError(m,"Interface method signatures cannot be opaque.",m.Spec.IsOpaque).values())
            }
            label:="invalid recursive type "+x.GetLeft().Name
            cyclic:=o.complexTypes.sourceCyclicInterfaceIn(s,rhs,ast.NewSourceAstSome(x.GetLeft()))
            out=scopedAppendMessages(out,sourceGhostError(x,label,cyclic).values())
        }
        return out,true
    default:return nil,false
    }
}
