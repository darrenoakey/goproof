// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original RefutePlugin.scala45–62 rule application and actual
// RefuteInfo inherited FailureExpectedInfo comment Nil.
package silver
import("strconv";"gobra-direct/viper/deps/sourcewriterlist")
type sourceRefuteInfoOwner struct{
 self *RefuteInfo
 refute *Refute
 comment sourcewriterlist.List[string]
}
func sourceNewRefuteInfo(refute *Refute)(*RefuteInfo,bool){
 if _,known:=sourceRefuteFields(refute);!known{return nil,false}
 comment:=sourcewriterlist.Nil[string]()
 x:=NewRefuteInfo(refute)
 x.sourceInfo=&sourceRefuteInfoOwner{self:x,refute:refute,comment:comment}
 _,known:=sourceRefuteInfoFields(x);return x,known
}
func sourceRefuteInfoFields(x *RefuteInfo)(*sourceRefuteInfoOwner,bool){
 if x==nil||x.sourceInfo==nil{return nil,false}
 o:=x.sourceInfo;if o.self!=x||o.refute!=x.refute||!o.comment.Known()||!o.comment.IsEmpty()||x.IsCached(){return nil,false}
 _,known:=sourceRefuteFields(o.refute);return o,known
}
func sourceRefuteRuleReplacement(r *Refute,count *int32)(Stmt,bool){
 o,known:=sourceRefuteFields(r);if !known||count==nil{return nil,false}
 exp:=o.exp // original stable extractor before the rule body
 *count=*count+1
 name:="__plugin_refute_nondet"+strconv.FormatInt(int64(*count),10)
 // Original LocalVarDecl first-list name, Bool then r.pos/defaults.
 decl:=NewLocalVarDecl(name,Bool,r.Pos(),NoInfo,NoTrafos)
 cond:=decl.LocalVar() // actual original lazy localVar
 // Original Assert(exp)(r.pos, RefuteInfo(r), NoTrafos).
 assertPos:=r.Pos()
 info,known:=sourceNewRefuteInfo(r);if !known{return nil,false}
 assertion:=NewAssert(exp,assertPos,info,NoTrafos)
 // Original inner Inhale(BoolLit(false)(r.pos))(r.pos,Synthesized).
 literal:=BoolLitObj.Apply(false,r.Pos(),NoInfo,NoTrafos)
 inhale:=NewInhale(literal,r.Pos(),Synthesized,NoTrafos)
 thenStmts:=sourcewriterlist.Literal[Stmt](assertion,inhale)
 thenDecls:=sourcewriterlist.Nil[Declaration]()
 thenSeq,known:=newSourceParsedSeqn(sourceParsedSeqnFields{statements:thenStmts,declarations:thenDecls},r.Pos(),NoInfo,NoTrafos)
 if !known{return nil,false}
 elseStmts:=sourcewriterlist.Nil[Stmt]()
 elseDecls:=sourcewriterlist.Nil[Declaration]()
 elseSeq,known:=newSourceParsedSeqn(sourceParsedSeqnFields{statements:elseStmts,declarations:elseDecls},r.Pos(),NoInfo,NoTrafos)
 if !known{return nil,false}
 branch:=NewIf(cond,thenSeq,elseSeq,r.Pos(),NoInfo,NoTrafos)
 outerStmts:=sourcewriterlist.Literal[Stmt](branch)
 outerDecls:=sourcewriterlist.Literal[Declaration](decl)
 return newSourceParsedSeqn(sourceParsedSeqnFields{statements:outerStmts,declarations:outerDecls},r.Pos(),NoInfo,NoTrafos)
}
