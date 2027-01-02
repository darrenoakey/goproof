// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// FastParser845–853 / ParseAst1488–1490 actual selected PIf
// and ElseIf optional continuation before position closure.
package silver
import(
    "gobra-direct/viper/deps/fastparse"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourcePIfOwner struct{
    self *PIf
    els sourceoption.Option[PIfContinuation]
}
func sourcePIfFields(x *PIf)(*sourcePIfOwner,bool){
    if !sourcePNodeOwned(x)||x.sourceIf==nil{return nil,false}
    o:=x.sourceIf
    return o,o.self==x&&sourcePDelimitedOptionMatches(x.els,o.els)
}
func newSourcePIf(k *PReserved,cond *PGrouped[PExp],thn *PSeqn,els sourceoption.Option[PIfContinuation],pos Pos)*PIf{
    x:=NewPIf(k,cond,thn,sourcePDelimitedProjection(els),pos)
    x.sourceIf=&sourcePIfOwner{x,els}
    if _,known:=sourcePIfFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed If continuation"})}
    return x
}
func sourceParserIf(b *FastParserBase)fastparse.P[func(*PReserved)PosFunc[*PIf]]{
    type parts=rt.Tuple2[rt.Tuple2[*PGrouped[PExp],*PSeqn],sourceoption.Option[PIfContinuation]]
    return fpWrap("ifThenElse",func()fastparse.P[parts]{
        head:=fastparse.Seq2(b.ParenthesizedExp(),b.StmtBlock(true))
        els:=fastparse.Map(fastparse.Opt(fpLw(b.ElseIfOrElse())),sourceParserOption[PIfContinuation])
        return fastparse.Seq2NW(head,els)
    },func(k *PReserved,t parts,pos Pos)*PIf{return newSourcePIf(k,t.F1.F1,t.F1.F2,t.F2,pos)})
}
func sourceParserElseIf(b *FastParserBase)fastparse.P[*PIf]{
    return b.posRule("elseIf",func()fastparse.P[PosFunc[*PIf]]{
        head:=fpSeq3(b.reservedKw(Elseif),b.ParenthesizedExp(),b.StmtBlock(true))
        els:=fastparse.Map(fastparse.Opt(fpLw(b.ElseIfOrElse())),sourceParserOption[PIfContinuation])
        return fastparse.Map(fastparse.Seq2NW(head,els),func(t rt.Tuple2[rt.Tuple3[*PReserved,*PGrouped[PExp],*PSeqn],sourceoption.Option[PIfContinuation]])PosFunc[*PIf]{
            return func(pos Pos)*PIf{return newSourcePIf(t.F1.F1,t.F1.F2,t.F1.F3,t.F2,pos)}
        })
    })
}
func sourcePIfChildFields(x *PIf,emit func(PNode)bool)bool{
    o,k:=sourcePIfFields(x);if !k{return false}
    return emit(x.keyword)&&emit(x.cond)&&emit(x.thn)&&(o.els.IsEmpty()||emit(o.els.Get()))
}
