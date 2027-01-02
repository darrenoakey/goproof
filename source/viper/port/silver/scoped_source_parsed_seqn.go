// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual parsed Seqn List primary ss/declarations, Statement.scala155
// original lazy scopedDecls and Nodes.scala local declarations collect.
package silver
import (
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
func sourceParsedSeqnExtensionDeclarations(s Stmt)(sourcewriterlist.List[Declaration],sourcewritervec.SourceWriterEffectVector[Declaration],bool){
 var no sourcewritervec.SourceWriterEffectVector[Declaration]
 if r,ok:=s.(*Refute);ok{if _,known:=sourceRefuteFields(r);!known{return sourcewriterlist.List[Declaration]{},no,false};return sourcewriterlist.Nil[Declaration](),no,true}
 if _,ok:=s.(ExtensionStmt);ok{return sourcewriterlist.List[Declaration]{},no,false}
 return sourcewriterlist.Nil[Declaration](),no,true
}
type sourceParsedSeqnFields struct{
 statements sourcewriterlist.List[Stmt]
 declarations sourcewriterlist.List[Declaration]
}
type sourceParsedSeqnOwner struct{
 self *Seqn
 fields sourceParsedSeqnFields
 scope sourcewriterlist.List[Declaration]
}
func sourceParsedSeqnMarked(x *Seqn)bool{return x!=nil&&x.sourceParsedSeqn!=nil}
func sourceParsedSeqnInputs(f sourceParsedSeqnFields)bool{
 if !f.statements.Known()||!f.declarations.Known(){return false}
 return sourcewriterlist.Forall(f.statements,func(s Stmt)bool{return sourcePureFunctionNodeOwned(s)})&&sourcewriterlist.Forall(f.declarations,func(d Declaration)bool{a,ok:=d.(*LocalVarDecl);return ok&&a!=nil&&a.Self()==a})
}
func newSourceParsedSeqn(f sourceParsedSeqnFields,pos Position,info Info,errT ErrorTrafo)(*Seqn,bool){
 if !sourceParsedSeqnInputs(f){return nil,false}
 x:=NewSeqn(f.statements.Values(),f.declarations.Values(),pos,info,errT)
 x.sourceParsedSeqn=&sourceParsedSeqnOwner{self:x,fields:f}
 _,known:=sourceParsedSeqnFieldsOf(x);return x,known
}
func sourceParsedSeqnFieldsOf(x *Seqn)(sourceParsedSeqnFields,bool){
 var no sourceParsedSeqnFields
 if !sourceParsedSeqnMarked(x)||x.Self()!=x||x.sourceOutlineVectors!=nil||x.sourceDefaultMethodSeqn!=nil||x.sourceMethodBackAssignments!=nil||x.sourceOutlineGeneratedLower!=nil{return no,false}
 o:=x.sourceParsedSeqn;f:=o.fields
 if o.self!=x||!sourceParsedSeqnInputs(f)||!sourceProgramListMatches(f.statements,x.ss)||!sourceProgramListMatches(f.declarations,x.scopedSeqnDeclarations){return no,false}
 return f,true
}
func sourceParsedSeqnScope(x *Seqn)[]Declaration{
 f,known:=sourceParsedSeqnFieldsOf(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Seqn scope owner"})}
 o:=x.sourceParsedSeqn
 native,known:=x.scopedDecls.GetQualified(func()([]Declaration,bool){
    // Actual ss.flatMap, canonical Nil for each non-extension.
    extension,known:=sourcewriterlist.FlatMapSeq(f.statements,sourceParsedSeqnExtensionDeclarations)
    if !known{return nil,false}
    o.scope=sourcewriterlist.Concat(f.declarations,extension)
    return o.scope.Values(),true
 },func(v []Declaration)bool{return sourceProgramListMatches(o.scope,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Seqn scope"})};return native
}
func sourceParsedSeqnNodes(x *Seqn)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node]
 f,known:=sourceParsedSeqnFieldsOf(x);if !known{return no,false}
 statements,known:=sourcewriterlist.CovariantView[Stmt,Node](f.statements);if !known{return no,false}
 locals:=sourcewriterlist.Collect(f.declarations,func(d Declaration)(*LocalVarDecl,bool){v,ok:=d.(*LocalVarDecl);return v,ok})
 declared,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](locals);if !known{return no,false}
 return sourcewriterlist.Concat(statements,declared),true
}
func sourceParsedSeqnWithMeta(x *Seqn,second []any)(*Seqn,bool){
 f,known:=sourceParsedSeqnFieldsOf(x);if !known||len(second)!=3{return nil,false}
 c:=x.Children();if len(c)!=2||!sourceProgramMetadataSlot(c[0],x.ss,f.statements)||!sourceProgramMetadataSlot(c[1],x.scopedSeqnDeclarations,f.declarations){return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 return newSourceParsedSeqn(f,pos,info,trafo)
}
