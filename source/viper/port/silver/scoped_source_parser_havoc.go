// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// FastParser835–840 actual optional implication pair and retained vars.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
type sourceParserHavocPair struct{lhs PExp;op *PReserved}
type sourceParserHavocOption=sourceoption.Option[*sourceParserHavocPair]
type sourceParserHavocOwner struct{
 self PStmt
 keyword *PReserved
 vars *PDelimited[*PLogicalVarDecl,*PReserved]
 colons *PReserved
 lhs sourceParserHavocOption
 rhs PExp
}
func sourceParserHavocProjection(lhs sourceParserHavocOption)rt.Option[rt.Tuple2[PExp,*PReserved]]{
 if lhs.IsEmpty(){return rt.None[rt.Tuple2[PExp,*PReserved]]()}
 p:=lhs.Get();return rt.Some(rt.T2(p.lhs,p.op))
}
func sourceParserHavocFields(s PStmt)(*sourceParserHavocOwner,bool){
 if !sourcePNodeOwned(s){return nil,false}
 var o *sourceParserHavocOwner;var k,c *PReserved;var vars *PDelimited[*PLogicalVarDecl,*PReserved];var lhs rt.Option[rt.Tuple2[PExp,*PReserved]];var rhs PExp
 switch x:=s.(type){
 case *PQuasihavoc:o=x.sourceHavoc;k=x.quasihavoc;lhs=x.lhs;rhs=x.e
 case *PQuasihavocall:o=x.sourceHavoc;k=x.quasihavocall;c=x.colons;vars=x.vars;lhs=x.lhs;rhs=x.e
 default:return nil,false
 }
 if o==nil||o.self!=s||o.keyword!=k||!sourcePNodeOwned(k)||o.colons!=c||o.vars!=vars||o.rhs!=rhs||!sourcePNodeOwned(rhs)||!o.lhs.Known()||o.lhs.IsDefined()!=lhs.IsDefined(){return nil,false}
 if vars!=nil{if !sourcePNodeOwned(c){return nil,false};if _,known:=sourcePDelimitedFields(vars);!known{return nil,false}}else if _,all:=s.(*PQuasihavocall);all{return nil,false}
 if o.lhs.IsDefined(){
    p:=o.lhs.Get();v:=lhs.Get()
    if p==nil||!sourcePNodeOwned(p.lhs)||!sourcePNodeOwned(p.op)||p.lhs!=v.F1||p.op!=v.F2{return nil,false}
 }
 return o,true
}
func sourceParserHavocLhs(b *FastParserBase)fastparse.P[sourceParserHavocOption]{
 original:=fastparse.Seq2(fastparse.NoCut(b.MagicWandExp(false)),b.reservedSym(ImpliesObj))
 return fastparse.Map(fastparse.Opt(original),func(v rt.Option[rt.Tuple2[PExp,*PReserved]])sourceParserHavocOption{
    if v.IsEmpty(){return sourceoption.None[*sourceParserHavocPair]()}
    p:=v.Get();return sourceoption.Some(&sourceParserHavocPair{p.F1,p.F2})
 })
}
func sourceParserQuasihavoc(b *FastParserBase)fastparse.P[func(*PReserved)PosFunc[*PQuasihavoc]]{
 type parts=rt.Tuple2[sourceParserHavocOption,PExp]
 return fpWrap("quasihavoc",func()fastparse.P[parts]{return fastparse.Seq2(sourceParserHavocLhs(b),b.Exp())},func(k *PReserved,t parts,pos Pos)*PQuasihavoc{
    x:=NewPQuasihavoc(k,sourceParserHavocProjection(t.F1),t.F2,pos)
    x.sourceHavoc=&sourceParserHavocOwner{self:x,keyword:k,lhs:t.F1,rhs:t.F2}
    if _,known:=sourceParserHavocFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Quasihavoc owner"})};return x
 })
}
func sourceParserQuasihavocall(b *FastParserBase)fastparse.P[func(*PReserved)PosFunc[*PQuasihavocall]]{
 type parts=rt.Tuple4[*PDelimited[*PLogicalVarDecl,*PReserved],*PReserved,sourceParserHavocOption,PExp]
 return fpWrap("quasihavocall",func()fastparse.P[parts]{
    return fpSeq4(b.NonEmptyIdnTypeList(PLogicalVarDeclObj.Apply),b.reservedSym(ColonColon),sourceParserHavocLhs(b),b.Exp())
 },func(k *PReserved,t parts,pos Pos)*PQuasihavocall{
    x:=NewPQuasihavocall(k,t.F1,t.F2,sourceParserHavocProjection(t.F3),t.F4,pos)
    x.sourceHavoc=&sourceParserHavocOwner{self:x,keyword:k,vars:t.F1,colons:t.F2,lhs:t.F3,rhs:t.F4}
    if _,known:=sourceParserHavocFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Quasihavocall owner"})};return x
 })
}
func sourceParserHavocChildren(s PStmt,emit func(PNode)bool)bool{
 o,known:=sourceParserHavocFields(s);if !known||!emit(o.keyword){return false}
 if o.vars!=nil&&(!emit(o.vars)||!emit(o.colons)){return false}
 if o.lhs.IsDefined(){p:=o.lhs.Get();if !emit(p.lhs)||!emit(p.op){return false}}
 return emit(o.rhs)
}
