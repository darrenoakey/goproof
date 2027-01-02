// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original RefuteASTExtension.scala17–20 and RefutePASTExtension23.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceRefuteOwner struct{self *Refute;exp Exp;nodes sourcewriterlist.List[Node]}
func sourceNewRefute(exp Exp,pos Position,info Info,errT ErrorTrafo)(*Refute,bool){
 if !sourcePureFunctionNodeOwned(exp){return nil,false}
 x:=NewRefute(exp,pos,info,errT)
 nodes:=sourcewriterlist.Literal[Node](exp)
 x.sourceRefute=&sourceRefuteOwner{x,exp,nodes}
 _,known:=sourceRefuteFields(x);return x,known
}
func sourceRefuteFields(x *Refute)(*sourceRefuteOwner,bool){
 if x==nil||!sourcePureFunctionNodeOwned(x)||x.sourceRefute==nil{return nil,false}
 o:=x.sourceRefute
 return o,o.self==x&&o.exp==x.exp&&sourcePureFunctionNodeOwned(o.exp)&&o.nodes.Known()&&o.nodes.Len()==1&&sourcewriterlist.Head(o.nodes)==o.exp
}
func sourceTranslatePRefute(t *Translator,x *PRefute)(Stmt,bool){
 o,known:=sourcePRefuteFields(x);if !known{return nil,false}
 e:=t.Exp(o.exp)
 pos,known:=sourceLiftTranslatorPosition(x);if !known{return nil,false}
 return sourceNewRefute(e,pos,NoInfo,NoTrafos)
}
