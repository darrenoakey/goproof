// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original RefutePlugin.scala30 and RefutePASTExtension.scala16–23
// actual selected parser/primary constructor/typechecker.
package silver
import("gobra-direct/viper/deps/fastparse";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourcePRefuteOwner struct{self *PRefute;keyword *PReserved;exp PExp}
func sourceNewPRefute(keyword *PReserved,e PExp,pos Pos)(*PRefute,bool){
 if !sourcePNodeOwned(keyword)||keyword.Rs()!=PRefuteKeyword||!sourcePNodeOwned(e){return nil,false}
 x:=NewPRefute(keyword,e,pos);x.sourceRefute=&sourcePRefuteOwner{x,keyword,e}
 return x,true
}
func sourcePRefuteFields(x *PRefute)(*sourcePRefuteOwner,bool){
 if !sourcePNodeOwned(x)||x.sourceRefute==nil{return nil,false}
 o:=x.sourceRefute
 return o,o.self==x&&o.keyword==x.refute&&sourcePNodeOwned(o.keyword)&&o.keyword.Rs()==PRefuteKeyword&&o.exp==x.e&&sourcePNodeOwned(o.exp)
}
func sourceParserRefute(b *FastParserBase)fastparse.P[*PRefute]{
 return b.posRule("refute",func()fastparse.P[PosFunc[*PRefute]]{
  return fastparse.Map(fastparse.Seq2(b.reservedKw(PRefuteKeyword),b.Exp()),func(p rt.Tuple2[*PReserved,PExp])PosFunc[*PRefute]{
   return func(pos Pos)*PRefute{v,known:=sourceNewPRefute(p.F1,p.F2,pos);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PRefute constructor"})};return v}
  })
 })
}
func sourceRefuteParserCallback(x *RefutePlugin,ctx *fastparse.Ctx)(PStmt,bool,bool){
 o,known:=sourceDefaultPluginFields(x);if !known||ctx==nil{return nil,false,false}
 v,matched:=sourceParserRefute(o.fp.Base())(ctx);return v,matched,true
}
func sourceTypeCheckerPRefute(t *TypeChecker,x *PRefute)(sourceoption.Option[sourcewriterlist.List[string]],bool){
 var no sourceoption.Option[sourcewriterlist.List[string]]
 o,known:=sourcePRefuteFields(x);if !known{return no,false}
 if !sourceTypeCheckerCheckExpr(t,o.exp,TypeHelper.Bool()){return no,false}
 return sourceoption.None[sourcewriterlist.List[string]](),true
}
