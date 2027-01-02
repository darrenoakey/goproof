// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Strategy.scala original unmatched child map and Rewritable repeated
// lazy Children equality on selected parsed List products.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceParsedStrategyMap[A Node](v sourcewriterlist.List[A],rewrite func(Node)(Node,bool))(sourcewriterlist.List[A],bool){
 return sourcewriterlist.MapQualified(v,func(x A)(A,bool){return sourceCallableRewriteValue(x,rewrite)})
}
func sourceParsedStrategyEqual[A Node](a,b sourcewriterlist.List[A],equal func(Node,Node)(bool,bool))(bool,bool){
 return sourcewriterlist.Equal(a,b,func(x,y A)(bool,bool){return equal(x,y)})
}
func sourceParsedStrategyMeta(n Node)(Position,Info,ErrorTrafo,bool){
 _=RewritableObj.primaryConstructors(n)
 m:=n.GetMetadata();if len(m)!=3{return nil,nil,nil,false}
 pos,ok:=m[0].(Position);if !ok{return nil,nil,nil,false}
 info,ok:=m[1].(Info);if !ok{return nil,nil,nil,false}
 trafo,ok:=m[2].(ErrorTrafo);return pos,info,trafo,ok
}
func sourceRewriteParsedSeqnChildren(x *Seqn,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Seqn,bool){
 f,known:=sourceParsedSeqnFieldsOf(x);if !known||rewrite==nil||equal==nil{return nil,false}
 c:=x.Children();if len(c)!=2||!sourceProgramMetadataSlot(c[0],x.ss,f.statements)||!sourceProgramMetadataSlot(c[1],x.scopedSeqnDeclarations,f.declarations){return nil,false}
 statements,known:=sourceParsedStrategyMap(f.statements,rewrite);if !known{return nil,false}
 named,known:=sourcewriterlist.NarrowView[Declaration,*LocalVarDecl](f.declarations);if !known{return nil,false}
 mappedNamed,known:=sourceParsedStrategyMap(named,rewrite);if !known{return nil,false}
 declarations,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](mappedNamed);if !known{return nil,false}
 c=x.Children();if len(c)!=2||!sourceProgramMetadataSlot(c[0],x.ss,f.statements){return nil,false}
 same,known:=sourceParsedStrategyEqual(f.statements,statements,equal);if !known{return nil,false}
 if same{
    if !sourceProgramMetadataSlot(c[1],x.scopedSeqnDeclarations,f.declarations){return nil,false}
    same,known=sourceParsedStrategyEqual(named,mappedNamed,equal);if !known{return nil,false}
 }
 if same{return x,true}
 pos,info,trafo,known:=sourceParsedStrategyMeta(x);if !known{return nil,false}
 return newSourceParsedSeqn(sourceParsedSeqnFields{statements:statements,declarations:declarations},pos,info,trafo)
}
func sourceRewriteParsedLabelChildren(x *Label,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Label,bool){
 f,known:=sourceParsedLabelFields(x);if !known||rewrite==nil||equal==nil{return nil,false}
 c:=x.Children();if len(c)!=2||!sourceCallableNameSlot(c[0],x.name)||!sourceProgramMetadataSlot(c[1],x.invs,f){return nil,false}
 mapped,known:=sourceParsedStrategyMap(f,rewrite);if !known{return nil,false}
 c=x.Children();if len(c)!=2||!sourceCallableNameSlot(c[0],x.name){return nil,false}
 same,known:=SourceCauseStringEqual(x.name,x.name);if !known{return nil,false}
 if same{if !sourceProgramMetadataSlot(c[1],x.invs,f){return nil,false};same,known=sourceParsedStrategyEqual(f,mapped,equal);if !known{return nil,false}}
 if same{return x,true}
 pos,info,trafo,known:=sourceParsedStrategyMeta(x);if !known{return nil,false}
 return newSourceParsedLabel(x.name,mapped,pos,info,trafo)
}
func sourceRewriteParsedPredicateChildren(x *Predicate,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Predicate,bool){
 o,known:=sourceParsedPredicateFields(x);if !known||o.partial||rewrite==nil||equal==nil{return nil,false}
 c:=x.Children();if len(c)!=3||!sourceCallableNameSlot(c[0],x.name)||!sourceProgramMetadataSlot(c[1],x.formalArgs,o.args)||!sourceCallableOptionSlot(c[2],o.body){return nil,false}
 args,known:=sourceParsedStrategyMap(o.args,rewrite);if !known{return nil,false}
 body,known:=sourceCallableMapOption(o.body,rewrite);if !known{return nil,false}
 c=x.Children();if len(c)!=3||!sourceCallableNameSlot(c[0],x.name){return nil,false}
 same,known:=SourceCauseStringEqual(x.name,x.name);if !known{return nil,false}
 if same{if !sourceProgramMetadataSlot(c[1],x.formalArgs,o.args){return nil,false};same,known=sourceParsedStrategyEqual(o.args,args,equal);if !known{return nil,false}}
 if same{if !sourceCallableOptionSlot(c[2],o.body){return nil,false};same,known=sourceAccessOptionEqual(o.body,body,func(a,b Exp)(bool,bool){return equal(a,b)});if !known{return nil,false}}
 if same{return x,true}
 pos,info,trafo,known:=sourceParsedStrategyMeta(x);if !known{return nil,false}
 return newSourceParsedPredicate(x.name,args,body,false,pos,info,trafo)
}
func sourceRewriteParsedMethodChildren(x *Method,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Method,bool){
 o,known:=sourceParsedMethodFields(x);if !known||o.partial||rewrite==nil||equal==nil{return nil,false};f:=o.fields
 c:=x.Children();if len(c)!=6||!sourceCallableNameSlot(c[0],x.name)||!sourceProgramMetadataSlot(c[1],x.formalArgs,f.Args)||!sourceProgramMetadataSlot(c[2],x.formalReturns,f.Returns)||!sourceProgramMetadataSlot(c[3],x.pres,f.Pres)||!sourceProgramMetadataSlot(c[4],x.posts,f.Posts)||!sourceMethodBodySlot(c[5],f.Body){return nil,false}
 args,known:=sourceParsedStrategyMap(f.Args,rewrite);if !known{return nil,false}
 returns,known:=sourceParsedStrategyMap(f.Returns,rewrite);if !known{return nil,false}
 pres,known:=sourceParsedStrategyMap(f.Pres,rewrite);if !known{return nil,false}
 posts,known:=sourceParsedStrategyMap(f.Posts,rewrite);if !known{return nil,false}
 body,known:=sourceMethodBodyMap(f.Body,rewrite);if !known{return nil,false}
 mapped:=ScopedSourceLibraryMethodFields{Args:args,Returns:returns,Pres:pres,Posts:posts,Body:body}
 same,known:=sourceLibraryMethodChildrenEqual(x,f,mapped,equal);if !known{return nil,false};if same{return x,true}
 pos,info,trafo,known:=sourceParsedStrategyMeta(x);if !known{return nil,false}
 return newSourceParsedMethod(x.name,mapped,false,pos,info,trafo)
}

func sourceRewriteParsedWhileChildren(x *While,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*While,bool){
 o,known:=sourceParsedWhileFields(x);if !known||rewrite==nil||equal==nil{return nil,false}
 c:=x.Children();if len(c)!=3||!sourceParsedFixedSlotMatches(c[0],o.cond)||!sourceProgramMetadataSlot(c[1],x.invs,o.invs)||!sourceParsedFixedSlotMatches(c[2],o.body){return nil,false}
 cond,known:=sourceCallableRewriteValue(o.cond,rewrite);if !known{return nil,false}
 invs,known:=sourceParsedStrategyMap(o.invs,rewrite);if !known{return nil,false}
 body,known:=sourceCallableRewriteValue(o.body,rewrite);if !known{return nil,false}
 c=x.Children();if len(c)!=3||!sourceParsedFixedSlotMatches(c[0],o.cond){return nil,false}
 same,known:=equal(o.cond,cond);if !known{return nil,false}
 if same{
    if !sourceProgramMetadataSlot(c[1],x.invs,o.invs){return nil,false}
    same,known=sourceParsedStrategyEqual(o.invs,invs,equal);if !known{return nil,false}
 }
 if same{
    if !sourceParsedFixedSlotMatches(c[2],o.body){return nil,false}
    same,known=equal(o.body,body);if !known{return nil,false}
 }
 if same{return x,true}
 pos,info,trafo,known:=sourceParsedStrategyMeta(x);if !known{return nil,false}
 return newSourceParsedWhile(cond,invs,body,pos,info,trafo)
}

func sourceRewriteParsedHavocChildren(s Stmt,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(Stmt,bool){
 o,known:=sourceParsedHavocFields(s);if !known||rewrite==nil||equal==nil{return nil,false}
 c:=s.Children();offset:=0
 var vars sourcewriterlist.List[*LocalVarDecl]
 if all,ok:=s.(*Quasihavocall);ok{
    if len(c)!=3||!sourceProgramMetadataSlot(c[0],all.vars,o.vars){return nil,false};offset=1
 }else if len(c)!=2{return nil,false}
 if !sourceCallableOptionSlot(c[offset],o.lhs)||!sourceParsedFixedSlotMatches(c[offset+1],o.exp){return nil,false}
 if offset==1{vars,known=sourceParsedStrategyMap(o.vars,rewrite);if !known{return nil,false}}
 lhs,known:=sourceCallableMapOption(o.lhs,rewrite);if !known{return nil,false}
 exp,known:=sourceCallableRewriteValue(o.exp,rewrite);if !known{return nil,false}
 c=s.Children();if len(c)!=offset+2{return nil,false}
 same:=true
 if offset==1{
    if !sourceProgramMetadataSlot(c[0],s.(*Quasihavocall).vars,o.vars){return nil,false}
    same,known=sourceParsedStrategyEqual(o.vars,vars,equal);if !known{return nil,false}
 }
 if same{
    if !sourceCallableOptionSlot(c[offset],o.lhs){return nil,false}
    same,known=sourceAccessOptionEqual(o.lhs,lhs,func(a,b Exp)(bool,bool){return equal(a,b)});if !known{return nil,false}
 }
 if same{
    if !sourceParsedFixedSlotMatches(c[offset+1],o.exp){return nil,false}
    same,known=equal(o.exp,exp);if !known{return nil,false}
 }
 if same{return s,true}
 pos,info,trafo,known:=sourceParsedStrategyMeta(s);if !known{return nil,false}
 if offset==1{return newSourceParsedHavocall(vars,lhs,exp,pos,info,trafo)}
 return newSourceParsedHavoc(lhs,exp,pos,info,trafo)
}
