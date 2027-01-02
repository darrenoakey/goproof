// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPlugin.scala47–54 actual selected source parser
// callbacks, physical Fastparse engine still held.
package silver
import("gobra-direct/viper/deps/fastparse";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
func sourceParserDecreasesCondition(b *FastParserBase)fastparse.P[*sourcePDecreasesCondition]{
 return fastparse.Map(fastparse.Seq2(b.reservedKw(PIfKeyword),b.Exp()),func(p rt.Tuple2[*PReserved,PExp])*sourcePDecreasesCondition{return &sourcePDecreasesCondition{p.F1,p.F2}})
}
func sourceParserDecreasesTuple(b *FastParserBase)fastparse.P[*PDecreasesTuple]{
 return b.posRule("decreasesTuple",func()fastparse.P[PosFunc[*PDecreasesTuple]]{
  tuple:=sourceParserDelimited(func()fastparse.P[PExp]{return fastparse.NoCut(b.Exp())},func()fastparse.P[*PReserved]{return b.reservedSym(Comma)},0,fastparse.MaxRep,-1,b.LineCol(),b.File_())
  condition:=fastparse.Map(fastparse.Opt(fpLw(sourceParserDecreasesCondition(b))),sourceParserOption[*sourcePDecreasesCondition])
  return fastparse.Map(fastparse.Seq2NW(tuple,condition),func(p rt.Tuple2[*PDelimited[PExp,*PReserved],sourceoption.Option[*sourcePDecreasesCondition]])PosFunc[*PDecreasesTuple]{
   return func(pos Pos)*PDecreasesTuple{v,known:=sourceNewPDecreasesTuple(p.F1,p.F2,pos);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source decreases tuple"})};return v}
  })
 })
}
func sourceParserDecreasesWildcard(b *FastParserBase)fastparse.P[*PDecreasesWildcard]{
 return b.posRule("decreasesWildcard",func()fastparse.P[PosFunc[*PDecreasesWildcard]]{
  wildcard:=b.reservedSym(PWildcardSym)
  condition:=fastparse.Map(fastparse.Opt(fpLw(sourceParserDecreasesCondition(b))),sourceParserOption[*sourcePDecreasesCondition])
  return fastparse.Map(fastparse.Seq2NW(wildcard,condition),func(p rt.Tuple2[*PReserved,sourceoption.Option[*sourcePDecreasesCondition]])PosFunc[*PDecreasesWildcard]{
   return func(pos Pos)*PDecreasesWildcard{v,known:=sourceNewPDecreasesWildcard(p.F1,p.F2,pos);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source decreases wildcard"})};return v}
  })
 })
}
func sourceParserDecreasesStar(b *FastParserBase)fastparse.P[*PDecreasesStar]{
 return b.posRule("decreasesStar",func()fastparse.P[PosFunc[*PDecreasesStar]]{
  return fastparse.Map(b.reservedSym(StarObj),func(s *PReserved)PosFunc[*PDecreasesStar]{
   return func(pos Pos)*PDecreasesStar{v,known:=sourceNewPDecreasesStar(s,pos);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source decreases star"})};return v}
  })
 })
}
func sourceParserDecreases(b *FastParserBase)fastparse.P[*PSpecification]{
 return b.posRule("decreases",func()fastparse.P[PosFunc[*PSpecification]]{
  keyword:=b.reservedKw(PDecreasesKeyword)
  exp:=fastparse.Alt(fpUp[PExp](sourceParserDecreasesWildcard(b)),fpUp[PExp](sourceParserDecreasesStar(b)),fpUp[PExp](sourceParserDecreasesTuple(b)))
  return fastparse.Map(fastparse.Seq2(keyword,exp),func(p rt.Tuple2[*PReserved,PExp])PosFunc[*PSpecification]{
   return func(pos Pos)*PSpecification{return NewPSpecification(p.F1,p.F2,pos)}
  })
 })
}
func sourceTerminationDecreasesCallback(x *TerminationPlugin,ctx *fastparse.Ctx)(*PSpecification,bool,bool){
 owner,known:=sourceDefaultPluginFields(x);if !known||ctx==nil{return nil,false,false}
 p,matched:=sourceParserDecreases(owner.fp.Base())(ctx)
 return p,matched,true
}
