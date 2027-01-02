// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1036/1514 actual PSimpleLiteral and PNewExp
// final val typeSubstitutions = Seq(PTypeSubstitution.id).
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceLiteralSubstitutionsOwner struct{
    self PExp
    list sourcewriterlist.List[PTypeSubstitution]
}
func(b *PExpBase)sourceLiteralBase()*PExpBase{return b}
func sourceLiteralBase(x PExp)(*PExpBase,bool){
    if !sourcePNodeOwned(x){return nil,false}
    actual,ok:=x.(interface{sourceLiteralBase()*PExpBase});if !ok{return nil,false}
    b:=actual.sourceLiteralBase()
    return b,b!=nil&&b.Self()==x
}
func sourceInitLiteralSubstitutions(x PExp){
    b,k:=sourceLiteralBase(x)
    if !k||b.sourceLiteralSubs!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual literal substitution constructor"})}
    id:=PTypeSubstitutionObj.Id()
    concrete,ok:=id.(*PTypeSubstitutionImpl)
    if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual literal identity substitution"})}
    if _,k:=sourceEmptyTypeSubstitutionFields(&concrete.PTypeSubstitutionBase);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual literal empty identity substitution"})}
    // Original actual Seq(id) List singleton, once per literal,
    // after PExp initial fields and before subclass type assignment.
    b.sourceLiteralSubs=&sourceLiteralSubstitutionsOwner{x,sourcewriterlist.Literal(id)}
}
func sourceLiteralSubstitutions(x PExp)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    b,k:=sourceLiteralBase(x);if !k||b.sourceLiteralSubs==nil{return no,false}
    o:=b.sourceLiteralSubs
    if o.self!=x||!o.list.Known()||o.list.Len()!=1{return no,false}
    id,ok:=sourcewriterlist.Head(o.list).(*PTypeSubstitutionImpl);if !ok{return no,false}
    if _,k:=sourceEmptyTypeSubstitutionFields(&id.PTypeSubstitutionBase);!k{return no,false}
    return o.list,true
}
func sourceLiteralSubstitutionsProjection(x PExp)[]PTypeSubstitution{
    v,k:=sourceLiteralSubstitutions(x)
    if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual literal retained substitution List"})}
    return v.Values()
}
