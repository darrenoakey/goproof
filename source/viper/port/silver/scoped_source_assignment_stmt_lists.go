// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Statement.scala40–47/82–98 concrete List source producer for
// original parsed MethodCall/NewStmt first-list fields.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceMethodCallListOwner struct{
    self *MethodCall
    name string
    args sourcewriterlist.List[Exp]
    targets sourcewriterlist.List[*LocalVar]
}
func sourceMethodCallListMarked(x *MethodCall)bool{return x!=nil&&x.sourceMethodCallList!=nil}
func newSourceMethodCallList(name string,args sourcewriterlist.List[Exp],targets sourcewriterlist.List[*LocalVar],pos Position,info Info,trafo ErrorTrafo)(*MethodCall,bool){
    if !args.Known()||!targets.Known()||!sourcewriterlist.Forall(args,sourcePureFunctionNodeOwnedExp)||
       !sourcewriterlist.Forall(targets,func(v *LocalVar)bool{return v!=nil&&v.Self()==v}){return nil,false}
    x:=NewMethodCall(name,args.Values(),targets.Values(),pos,info,trafo)
    x.sourceMethodCallList=&sourceMethodCallListOwner{x,name,args,targets}
    _,k:=sourceMethodCallListFields(x);return x,k
}
func sourceMethodCallListFields(x *MethodCall)(*sourceMethodCallListOwner,bool){
    if !sourceMethodCallListMarked(x)||x.Self()!=x||ScopedSourceMethodCallVectorsMarked(x){return nil,false}
    o:=x.sourceMethodCallList
    if o.self!=x||o.name!=x.methodName||!sourceProgramListMatches(o.args,x.args)||!sourceProgramListMatches(o.targets,x.targets)||
       !sourcewriterlist.Forall(o.args,sourcePureFunctionNodeOwnedExp)||!sourcewriterlist.Forall(o.targets,func(v *LocalVar)bool{return v!=nil&&v.Self()==v}){return nil,false}
    return o,true
}
func sourceMethodCallListNodes(x *MethodCall)(sourcewriterlist.List[Node],bool){
    var no sourcewriterlist.List[Node]
    o,k:=sourceMethodCallListFields(x);if !k{return no,false}
    args,k:=sourcewriterlist.CovariantView[Exp,Node](o.args);if !k{return no,false}
    targets,k:=sourcewriterlist.CovariantView[*LocalVar,Node](o.targets);if !k{return no,false}
    return sourcewriterlist.Concat(args,targets),true
}
type sourceNewStmtListOwner struct{
    self *NewStmt
    lhs *LocalVar
    fields sourcewriterlist.List[*Field]
}
func sourceNewStmtListMarked(x *NewStmt)bool{return x!=nil&&x.sourceNewStmtList!=nil}
func newSourceNewStmtList(lhs *LocalVar,fields sourcewriterlist.List[*Field],pos Position,info Info,trafo ErrorTrafo)(*NewStmt,bool){
    if lhs==nil||lhs.Self()!=lhs||!fields.Known()||!sourcewriterlist.Forall(fields,func(f *Field)bool{return f!=nil&&f.Self()==f}){return nil,false}
    x:=NewNewStmt(lhs,fields.Values(),pos,info,trafo)
    x.sourceNewStmtList=&sourceNewStmtListOwner{x,lhs,fields}
    _,k:=sourceNewStmtListFields(x);return x,k
}
func sourceNewStmtListFields(x *NewStmt)(*sourceNewStmtListOwner,bool){
    if !sourceNewStmtListMarked(x)||x.Self()!=x{return nil,false}
    o:=x.sourceNewStmtList
    if o.self!=x||o.lhs!=x.lhs||o.lhs==nil||o.lhs.Self()!=o.lhs||
       !sourceProgramListMatches(o.fields,x.fields)||!sourcewriterlist.Forall(o.fields,func(f *Field)bool{return f!=nil&&f.Self()==f}){return nil,false}
    return o,true
}
func sourceNewStmtListNodes(x *NewStmt)(sourcewriterlist.List[Node],bool){
    var no sourcewriterlist.List[Node]
    o,k:=sourceNewStmtListFields(x);if !k{return no,false}
    // Original Seq(target) ++ fields, fresh singleton then retained
    // covariant actual fields List suffix.
    lhs:=sourcewriterlist.Literal[Node](o.lhs)
    fields,k:=sourcewriterlist.CovariantView[*Field,Node](o.fields);if !k{return no,false}
    return sourcewriterlist.Concat(lhs,fields),true
}
