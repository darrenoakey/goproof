// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Actual FastParser874–875 and ParseAst1472 retained proofScript Option.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
type sourcePPackageWandOwner struct{
 self *PPackageWand
 keyword *PReserved
 expression PExp
 proof sourceoption.Option[*PSeqn]
}
func sourcePPackageWandFields(x *PPackageWand)(*sourcePPackageWandOwner,bool){
 if !sourcePNodeOwned(x)||x.sourcePackage==nil{return nil,false}
 o:=x.sourcePackage
 if o.self!=x||o.keyword!=x.pckg||!sourcePNodeOwned(o.keyword)||!sourcePNodeOwned(o.expression)||o.expression!=x.e||!sourcePDelimitedOptionMatches(x.proofScript,o.proof){return nil,false}
 if o.proof.IsDefined(){if _,known:=sourcePSeqnFields(o.proof.Get());!known{return nil,false}}
 return o,true
}
func newSourcePPackageWand(k *PReserved,e PExp,proof sourceoption.Option[*PSeqn],pos Pos)*PPackageWand{
 x:=NewPPackageWand(k,e,sourcePDelimitedProjection(proof),pos)
 x.sourcePackage=&sourcePPackageWandOwner{x,k,e,proof}
 if _,known:=sourcePPackageWandFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual PPackageWand owner"})}
 return x
}
func sourceParserPackageWand(b *FastParserBase)fastparse.P[func(*PReserved)PosFunc[*PPackageWand]]{
 type parts=rt.Tuple2[PExp,sourceoption.Option[*PSeqn]]
 return fpWrap("packageWand",func()fastparse.P[parts]{
    wand:=b.MagicWandExp(false)
    proof:=fastparse.Map(fastparse.Opt(fpLw(b.StmtBlock(true))),sourceParserOption[*PSeqn])
    return fastparse.Seq2NW(wand,proof)
 },func(k *PReserved,t parts,pos Pos)*PPackageWand{return newSourcePPackageWand(k,t.F1,t.F2,pos)})
}
func sourcePPackageWandChildren(x *PPackageWand,emit func(PNode)bool)bool{
 o,known:=sourcePPackageWandFields(x);if !known{return false}
 return emit(o.keyword)&&emit(o.expression)&&(o.proof.IsEmpty()||emit(o.proof.Get()))
}
