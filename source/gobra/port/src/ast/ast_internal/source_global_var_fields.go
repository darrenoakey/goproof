// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Program GlobalVarDecl first-list vectors.
package internal
import "gobra-direct/reporting"
type SourceGlobalVarFields struct{Left SourceDesugarResultVector[*GlobalVar];Statements SourceDesugarResultVector[Stmt]}
type sourceGlobalVarOwner struct{self *GlobalVarDecl;fields SourceGlobalVarFields}
func NewSourceGlobalVarDecl(fields SourceGlobalVarFields,src reporting.ParserInfo)*GlobalVarDecl{
    p:=NewGlobalVarDecl(fields.Left.Values(),fields.Statements.Values(),src)
    p.sourceGlobalVarFields=&sourceGlobalVarOwner{self:p,fields:fields}
    return p
}
func(p *GlobalVarDecl)ScopedSourceGlobalVarMarked()bool{return p!=nil&&p.sourceGlobalVarFields!=nil}
func(p *GlobalVarDecl)ScopedSourceGlobalVarFields()(SourceGlobalVarFields,bool){
    var no SourceGlobalVarFields
    if !p.ScopedSourceGlobalVarMarked(){return no,false}
    o:=p.sourceGlobalVarFields;f:=o.fields
    if o.self!=p||!sourceMemberNodeVectorBound(f.Left,p.Left)||!sourceMemberNodeVectorBound(f.Statements,p.DeclStmts){return no,false}
    return f,true
}
