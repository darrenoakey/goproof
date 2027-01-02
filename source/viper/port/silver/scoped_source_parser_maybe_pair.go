// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// FastParser602–606 / ParseAst1214 actual PMaybePairArgument
// optional comma/value tuple at parser success before curried pos.
package silver
import(
    "gobra-direct/viper/deps/fastparse"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourceMaybePairSuffix[U any] struct{comma *PReserved;value U}
type sourceMaybePairOwner[T,U any] struct{
    self *PMaybePairArgument[T,U]
    first T
    second sourceoption.Option[*sourceMaybePairSuffix[U]]
}
func sourceParserMaybePairOption[U any](v rt.Option[rt.Tuple2[*PReserved,U]])sourceoption.Option[*sourceMaybePairSuffix[U]]{
    if v.IsEmpty(){return sourceoption.None[*sourceMaybePairSuffix[U]]()}
    p:=v.Get();return sourceoption.Some(&sourceMaybePairSuffix[U]{p.F1,p.F2})
}
func sourceMaybePairFields[T,U any](x *PMaybePairArgument[T,U])(*sourceMaybePairOwner[T,U],bool){
    if x==nil||!sourcePNodeOwned(x)||x.sourceMaybePair==nil{return nil,false}
    o:=x.sourceMaybePair
    if o.self!=x||!sourcePDelimitedRef(o.first,x.first)||!o.second.Known()||o.second.IsEmpty()!=x.second.IsEmpty(){return nil,false}
    if !o.second.IsEmpty(){
        v,raw:=o.second.Get(),x.second.Get()
        if v==nil||!sourcePDelimitedRef(v.comma,raw.F1)||!sourcePDelimitedRef(v.value,raw.F2){return nil,false}
    }
    return o,true
}
func newSourceMaybePair[T,U any](first T,second sourceoption.Option[*sourceMaybePairSuffix[U]],pos Pos)*PMaybePairArgument[T,U]{
    if !second.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed MaybePair suffix"})}
    raw:=rt.None[rt.Tuple2[*PReserved,U]]()
    if !second.IsEmpty(){
        v:=second.Get()
        if v==nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed MaybePair tuple"})}
        raw=rt.Some(rt.T2(v.comma,v.value))
    }
    x:=NewPMaybePairArgument(first,raw,pos)
    x.sourceMaybePair=&sourceMaybePairOwner[T,U]{x,first,second}
    if _,k:=sourceMaybePairFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed MaybePair owner"})}
    return x
}
func sourceParserMaybePair[T,U any](b *FastParserBase,t fastparse.P[T],u fastparse.P[U])fastparse.P[*PMaybePairArgument[T,U]]{
    return b.posRule("maybePairArgument",func()fastparse.P[PosFunc[*PMaybePairArgument[T,U]]]{
        suffix:=fastparse.Map(fastparse.Opt(fpLw(fastparse.Seq2(b.reservedSym(Comma),u))),sourceParserMaybePairOption[U])
        return fastparse.Map(fastparse.Seq2NW(t,suffix),func(v rt.Tuple2[T,sourceoption.Option[*sourceMaybePairSuffix[U]]])PosFunc[*PMaybePairArgument[T,U]]{
            return func(pos Pos)*PMaybePairArgument[T,U]{return newSourceMaybePair(v.F1,v.F2,pos)}
        })
    })
}
func(x *PMaybePairArgument[T,U])sourceResolverChildFields(emit func(PNode)bool)bool{
    o,k:=sourceMaybePairFields(x);if !k{return false}
    if !sourcePNodeSelectedValue(o.first,emit){return false}
    if o.second.IsEmpty(){return true}
    v:=o.second.Get()
    return emit(v.comma)&&sourcePNodeSelectedValue(v.value,emit)
}
