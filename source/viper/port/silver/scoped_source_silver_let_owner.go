// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Expression.scala559–572 actual Let eager body type then singleton
// source scopedDecls, original first-list owner and metadata constructor.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceSilverLetOwner struct{self *Let;variable *LocalVarDecl;exp,body Exp;typ Type;scope sourcewriterlist.List[Declaration]}
func sourceSilverLetFields(x *Let)(*sourceSilverLetOwner,bool){
 if !sourcePureFunctionNodeOwned(x)||x.sourceLet==nil{return nil,false}
 o:=x.sourceLet
 if o.self!=x||o.variable!=x.variable||o.exp!=x.exp||o.body!=x.body||o.typ!=x.typ||!sourcePureFunctionNodeOwned(o.variable)||!sourcePureFunctionNodeOwned(o.exp)||!sourcePureFunctionNodeOwned(o.body)||!sourcePureFunctionNodeOwned(o.typ)||!sourceProgramListMatches(o.scope,x.scopedDecls){return nil,false}
 return o,true
}
func sourceNewSilverLet(variable *LocalVarDecl,exp,body Exp,pos Position,info Info,errT ErrorTrafo)(*Let,bool){
 if !sourcePureFunctionNodeOwned(variable)||!sourcePureFunctionNodeOwned(exp)||!sourcePureFunctionNodeOwned(body){return nil,false}
 x:=&Let{variable:variable,exp:exp,body:body}
 x.pos,x.info,x.errT=pos,info,errT;x.InitSelf(x);x.sourceInitSimplified(x)
 // Original actual eager val typ = body.typ before scopedDecls.
 x.typ=body.Typ();if !sourcePureFunctionNodeOwned(x.typ){return nil,false}
 scope:=sourcewriterlist.Literal[Declaration](variable)
 x.scopedDecls=scope.Values();x.sourceLet=&sourceSilverLetOwner{x,variable,exp,body,x.typ,scope}
 _,k:=sourceSilverLetFields(x);return x,k
}
func sourceSilverLetWithMeta(x *Let,second []any)(*Let,bool){
 o,k:=sourceSilverLetFields(x);if !k||len(second)!=3{return nil,false}
 c:=x.Children();if len(c)!=3||c[0]!=o.variable||c[1]!=o.exp||c[2]!=o.body{return nil,false}
 pos,k:=second[0].(Position);if !k{return nil,false}
 info,k:=second[1].(Info);if !k{return nil,false}
 trafo,k:=second[2].(ErrorTrafo);if !k{return nil,false}
 return sourceNewSilverLet(o.variable,o.exp,o.body,pos,info,trafo)
}
