// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Silver Statements.scala33–74 and Statement.scala155–160.
// Actual Statements.undeclLocalVars addDecls source dependency for
// writtenVars While. It is not Gobra ViperUtil's copied explicit Seqn
// declaration callback. No loop intersection or ordinary replacement.
package scalasilver

import vpr "gobra-direct/viper/silver"

func sourceSilverUndeclAddDecls(n vpr.Node,decls []*vpr.LocalVarDecl)([]*vpr.LocalVarDecl,bool){
    if x,ok:=n.(*vpr.Seqn);ok{
        if vpr.ScopedSourceMethodBackAssignmentsMarked(x){
            actual,known:=vpr.ScopedSourceMethodBackAssignmentDerivedDecls(x)
            if !known||len(actual)!=0{return nil,false}
            // Actual Nil collect contributes no declaration and
            // preserves the prior source context's values.
            return decls,true
        }
        // Source Seqn.scopedDecls is lazy, collecting extension
        // declarations from ss. Only actual retained writer sites and
        // their known non-extension concrete statements are admitted.
        // Never call an arbitrary extension's declarations callback.
        statements,expected,known:=vpr.ScopedSourceOutlineWriterSeqnFields(x)
        if !known{return nil,false}
        for _,stmt:=range statements{
            if !sourceOutlineNodeAdmitted(stmt){return nil,false}
            if _,extension:=stmt.(vpr.ExtensionStmt);extension{return nil,false}
        }
        // Actual source attribute demand BEFORE collect LocalVarDecl.
        // The selected known non-extension source body contributes Nil.
        actual:=x.ScopedDecls()
        if len(actual)!=len(expected){return nil,false}
        locals:=make([]*vpr.LocalVarDecl,0,len(actual))
        for i,d:=range actual{
            if d!=expected[i]{return nil,false}
            switch v:=d.(type){
            case *vpr.LocalVarDecl:
                if !sourceOutlineNodeAdmitted(v){return nil,false}
                locals=append(locals,v)
            case *vpr.Label:
                if !vpr.ScopedSourceControlLabelBound(v){return nil,false}
            default:return nil,false
            }
        }
        return append(append([]*vpr.LocalVarDecl(nil),decls...),locals...),true
    }
    // The other original enter cases and their field demand order
    // are identical in Statements and Gobra's copied utility.
    return sourceOutlineAddDecls(n,decls)
}

// Actual Silver source operand s.undeclLocalVars; unlike BodyFree,
// preserve the ordered strict List result, not a Set conversion.
// The initial source context is Nil and original reducer runs once.
func(d *SourceOutlineLocalVarCollections)sourceSilverUndeclLocalVars(s vpr.Stmt)([]*vpr.LocalVar,bool){
    if d==nil||d.ops==nil{return nil,false}
    return d.sourceOutlineReduceWithDecls(s,nil,make(map[vpr.Node]bool),sourceSilverUndeclAddDecls)
}
