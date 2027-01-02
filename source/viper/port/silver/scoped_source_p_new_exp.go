// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// FastParser.scala756–758 actual selected newExp fields Left/Right,
// original source PGrouped and private compatibility projection.
package silver
import(
    "gobra-direct/viper/deps/fastparse"
    "gobra-direct/viper/rt"
)
type sourcePNewFieldChoice struct{
    self *sourcePNewFieldChoice
    star *PReserved
    fields *PDelimited[*PIdnRef,*PReserved]
}
func sourceNewPNewLeft(star *PReserved)*sourcePNewFieldChoice{
    x:=&sourcePNewFieldChoice{star:star};x.self=x;return x
}
func sourceNewPNewRight(fields *PDelimited[*PIdnRef,*PReserved])*sourcePNewFieldChoice{
    x:=&sourcePNewFieldChoice{fields:fields};x.self=x;return x
}
func(v *sourcePNewFieldChoice)known()bool{
    if v==nil||v.self!=v||(v.star==nil)==(v.fields==nil){return false}
    if v.star!=nil{return sourcePNodeOwned(v.star)}
    _,known:=sourcePDelimitedFields(v.fields);return known
}
type sourcePNewExpOwner struct{
    self *PNewExp
    keyword *PReserved
    actual *PGrouped[*sourcePNewFieldChoice]
    projected *PGrouped[rt.Either[*PReserved,*PDelimited[*PIdnRef,*PReserved]]]
    choice *sourcePNewFieldChoice
}
func sourcePNewExpMarked(x *PNewExp)bool{return x!=nil&&x.sourceNewExp!=nil}
func sourcePNewExpFields(x *PNewExp)(*sourcePNewExpOwner,bool){
    if !sourcePNewExpMarked(x)||!sourcePNodeOwned(x){return nil,false}
    o:=x.sourceNewExp
    if o.self!=x||!sourcePDelimitedRef(o.keyword,x.keyword)||!sourcePDelimitedRef(o.projected,x.fields)||!sourcePNodeOwned(o.actual)||!sourcePNodeOwned(o.projected)||
       o.actual.Inner()!=o.choice||!o.choice.known()||!sourcePDelimitedRef(o.actual.L(),o.projected.L())||!sourcePDelimitedRef(o.actual.R(),o.projected.R()){return nil,false}
    projection:=o.projected.Inner()
    if o.choice.star!=nil{
        if !projection.IsLeft()||projection.LeftGet()!=o.choice.star{return nil,false}
    }else if !projection.IsRight()||projection.RightGet()!=o.choice.fields{return nil,false}
    return o,true
}
func sourceNewPNewExp(keyword *PReserved,actual *PGrouped[*sourcePNewFieldChoice],pos Pos)*PNewExp{
    if !sourcePNodeOwned(actual)||!actual.Inner().known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PNewExp grouped fields"})}
    choice:=actual.Inner()
    var native rt.Either[*PReserved,*PDelimited[*PIdnRef,*PReserved]]
    if choice.star!=nil{native=rt.Left[*PReserved,*PDelimited[*PIdnRef,*PReserved]](choice.star)}else{native=rt.Right[*PReserved,*PDelimited[*PIdnRef,*PReserved]](choice.fields)}
    // Native compatibility object only; actual source PGrouped and
    // original fresh Either occurrence retained independently.
    projected:=NewPGrouped(actual.L(),native,actual.R(),actual.Pos())
    x:=NewPNewExp(keyword,projected,pos)
    x.sourceNewExp=&sourcePNewExpOwner{x,keyword,actual,projected,choice}
    if _,known:=sourcePNewExpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PNewExp constructor"})}
    return x
}
func sourceParserNewExpFields(b *FastParserBase)fastparse.P[*sourcePNewFieldChoice]{
    return fastparse.Def("newExpFields",func()fastparse.P[*sourcePNewFieldChoice]{
        return fastparse.Alt(
            fastparse.Map(b.reservedSym(StarObj),sourceNewPNewLeft),
            fastparse.Def("newExpFields",func()fastparse.P[*sourcePNewFieldChoice]{
                return fastparse.Map(b.commaDelimited(b.Idnref[*PFieldDecl](),0),sourceNewPNewRight)
            }),
        )
    })
}
func sourceParserNewExp(b *FastParserBase)fastparse.P[func(*PReserved)PosFunc[*PNewExp]]{
    return fpWrap("newExp",func()fastparse.P[*PGrouped[*sourcePNewFieldChoice]]{
        return b.parens(sourceParserNewExpFields(b))
    },sourceNewPNewExp)
}
