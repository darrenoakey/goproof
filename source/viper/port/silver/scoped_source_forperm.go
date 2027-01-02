// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Expression.scala578/706–723 and Nodes.scala92 actual selected
// ForPerm original List primary fields and eager covariant scope.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceForPermOwner struct{
    self *ForPerm
    vars sourcewriterlist.List[*LocalVarDecl]
    scope sourcewriterlist.List[Declaration]
    resource ResourceAccess
    body Exp
    check sourcewriterlist.List[*ConsistencyError]
}
func sourceForPermMarked(x *ForPerm)bool{return x!=nil&&x.sourceForPerm!=nil}
func newSourceForPerm(vars sourcewriterlist.List[*LocalVarDecl],resource ResourceAccess,body Exp,pos Position,info Info,trafo ErrorTrafo)(*ForPerm,bool){
    if !vars.Known()||!sourcePureFunctionNodeOwned(resource)||!sourcePureFunctionNodeOwned(body)||
       !sourcewriterlist.Forall(vars,func(d *LocalVarDecl)bool{return d!=nil&&d.Self()==d}){return nil,false}
    // Original QuantifiedExp.scopedDecls is actual variables same
    // reference, retained covariantly, not a reconstructed source list.
    scope,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](vars);if !known{return nil,false}
    x:=NewForPerm(vars.Values(),resource,body,pos,info,trafo)
    x.sourceForPerm=&sourceForPermOwner{self:x,vars:vars,scope:scope,resource:resource,body:body}
    _,known=sourceForPermFields(x);return x,known
}
func sourceForPermFields(x *ForPerm)(*sourceForPermOwner,bool){
    if !sourceForPermMarked(x)||x.Self()!=x{return nil,false}
    o:=x.sourceForPerm
    if o.self!=x||o.resource!=x.resource||o.body!=x.body||!sourcePureFunctionNodeOwned(o.resource)||!sourcePureFunctionNodeOwned(o.body)||
       !sourceProgramListMatches(o.vars,x.variables)||!sourceProgramListMatches(o.scope,x.scopedDecls){return nil,false}
    if !sourcewriterlist.Forall(o.vars,func(d *LocalVarDecl)bool{return d!=nil&&d.Self()==d}){return nil,false}
    same,known:=sourcewriterlist.Same(o.vars,o.scope);if !known||!same{return nil,false}
    return o,true
}
func sourceForPermNodes(x *ForPerm)(sourcewriterlist.List[Node],bool){
    var no sourcewriterlist.List[Node]
    o,known:=sourceForPermFields(x);if !known{return no,false}
    vars,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](o.vars);if !known{return no,false}
    // Original independent v :+ resource :+ exp. Then independent
    // Nodes Typed suffix (case t:Typed => subnodes ++ Seq(t.typ)).
    first:=sourcewriterlist.AppendOne(vars,Node(o.resource))
    second:=sourcewriterlist.AppendOne(first,Node(o.body))
    return sourcewriterlist.Concat(second,sourcewriterlist.Literal[Node](x.Typ())),true
}
