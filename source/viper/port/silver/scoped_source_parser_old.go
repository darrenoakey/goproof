// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// FastParser473–477 actual oldLabel Either and source optional
// grouped old label before independent expression group.
package silver
import(
    "gobra-direct/viper/deps/fastparse"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourceOldLabelChoice struct{self *sourceOldLabelChoice;lhs *PReserved;ref *PIdnRef}
func sourceOldLabelLeft(lhs *PReserved)*sourceOldLabelChoice{x:=&sourceOldLabelChoice{lhs:lhs};x.self=x;return x}
func sourceOldLabelRight(ref *PIdnRef)*sourceOldLabelChoice{x:=&sourceOldLabelChoice{ref:ref};x.self=x;return x}
func(x *sourceOldLabelChoice)known()bool{
    if x==nil||x.self!=x||(x.lhs==nil)==(x.ref==nil){return false}
    if x.lhs!=nil{return sourcePNodeOwned(x.lhs)&&x.lhs.Rs()==LhsObj}
    _,k:=sourceIdnUseFields(x.ref);return k
}
type sourcePOldOwner struct{
    self *POldExp
    actual sourceoption.Option[*PGrouped[*sourceOldLabelChoice]]
    projected *PGrouped[rt.Either[*PReserved,*PIdnRef]]
}
func sourcePOldFields(x *POldExp)(*sourcePOldOwner,bool){
    if !sourcePNodeOwned(x)||x.sourceOld==nil{return nil,false}
    o:=x.sourceOld
    if o.self!=x||!o.actual.Known()||o.actual.IsEmpty()!=x.label.IsEmpty(){return nil,false}
    if o.actual.IsEmpty(){return o,o.projected==nil}
    a:=o.actual.Get();p:=o.projected
    if !sourcePNodeOwned(a)||!sourcePDelimitedRef(p,x.label.Get())||!sourcePDelimitedRef(a.L(),p.L())||!sourcePDelimitedRef(a.R(),p.R()){return nil,false}
    choice:=a.Inner();if !choice.known(){return nil,false}
    raw:=p.Inner()
    if choice.lhs!=nil{return o,raw.IsLeft()&&sourcePDelimitedRef(choice.lhs,raw.LeftGet())}
    return o,raw.IsRight()&&sourcePDelimitedRef(choice.ref,raw.RightGet())
}
func newSourcePOld(k *PReserved,label sourceoption.Option[*PGrouped[*sourceOldLabelChoice]],e *PGrouped[PExp],pos Pos)*POldExp{
    if !label.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed old optional label"})}
    raw:=rt.None[*PGrouped[rt.Either[*PReserved,*PIdnRef]]]()
    var projected *PGrouped[rt.Either[*PReserved,*PIdnRef]]
    if !label.IsEmpty(){
        a:=label.Get()
        if !sourcePNodeOwned(a){panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed old label group"})}
        choice:=a.Inner()
        if !choice.known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed old label Either"})}
        var either rt.Either[*PReserved,*PIdnRef]
        if choice.lhs!=nil{either=rt.Left[*PReserved,*PIdnRef](choice.lhs)}else{either=rt.Right[*PReserved,*PIdnRef](choice.ref)}
        projected=NewPGrouped(a.L(),either,a.R(),a.Pos())
        raw=rt.Some(projected)
    }
    x:=&POldExp{op:k,label:raw,e:e}
    x.InitPExp(x,pos);x.InitPOpApp()
    x.sourceOld=&sourcePOldOwner{x,label,projected}
    if _,k:=sourcePOldFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed old source owner"})}
    if !sourceBindParserOp(x,&x.POpAppMixin,k,4,e.Inner()){panic(SourceAnnotationInfoUnavailable{Stage:"actual source old args/signatures"})}
    x.signatures=x.sourceOp.signatures.Values()
    return x
}
func sourceParserOldLabel(b *FastParserBase)fastparse.P[*sourceOldLabelChoice]{
    return fastparse.Def("oldLabel",func()fastparse.P[*sourceOldLabelChoice]{
        return fastparse.Alt(fastparse.Map(b.reservedKw(LhsObj),sourceOldLabelLeft),fastparse.Map(b.Idnref[*PLabel](),sourceOldLabelRight))
    })
}
func sourceParserOld(b *FastParserBase)fastparse.P[func(*PReserved)PosFunc[*POldExp]]{
    type parts=rt.Tuple2[sourceoption.Option[*PGrouped[*sourceOldLabelChoice]],*PGrouped[PExp]]
    return fastparse.Map(fastparse.Def("old",func()fastparse.P[parts]{
        label:=fastparse.Map(fastparse.Opt(b.brackets(sourceParserOldLabel(b))),sourceParserOption[*PGrouped[*sourceOldLabelChoice]])
        return fastparse.Seq2(label,b.parens(b.Exp()))
    }),func(v parts)func(*PReserved)PosFunc[*POldExp]{
        return func(k *PReserved)PosFunc[*POldExp]{return func(pos Pos)*POldExp{return newSourcePOld(k,v.F1,v.F2,pos)}}
    })
}
func sourcePOldChildFields(x *POldExp,emit func(PNode)bool)bool{
    o,k:=sourcePOldFields(x);if !k{return false}
    if !emit(x.op){return false}
    if !o.actual.IsEmpty()&&!emit(o.actual.Get()){return false}
    return emit(x.e)
}
