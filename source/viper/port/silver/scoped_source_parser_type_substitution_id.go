// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala723–725/829–846 actual selected immutable empty
// PTypeSubstitution and companion id from Seq().toMap.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceEmptyTypeSubstitutionOwner struct{
    self PTypeSubstitution
    base *PTypeSubstitutionBase
    map0 *scopedSourceDomainMap0Cell
    native rt.Map[string,PType]
    generalise bool
}
type sourceEmptyTypeSubstitutionValues struct{
    map0 *scopedSourceDomainMap0Cell
}
func sourceEmptyTypeSubstitutionFields(x *PTypeSubstitutionBase)(*sourceEmptyTypeSubstitutionOwner,bool){
    if x==nil||x.sourceEmptySubstitution==nil||x.sourcePositiveSubstitution!=nil{return nil,false}
    o:=x.sourceEmptySubstitution
    actual,known:=sourceParserSubstitutionBaseOf(o.self)
    if !known||x.Self()!=o.self||actual!=x||o.base!=x||o.map0!=scopedSourceDomainMap0||o.native!=x.m||!x.m.IsEmpty()||x.canGeneralise!=o.generalise{return nil,false}
    return o,true
}
func sourceNewEmptyTypeSubstitution(generalise bool)(*PTypeSubstitutionImpl,bool){
    x:=&PTypeSubstitutionImpl{}
    return x,sourceBindEmptyTypeSubstitution(x,&x.PTypeSubstitutionBase,generalise)
}
func sourceBindEmptyTypeSubstitution(self PTypeSubstitution,base *PTypeSubstitutionBase,generalise bool)bool{
    actual,known:=sourceParserSubstitutionBaseOf(self)
    if !known||actual!=base||base.sourceEmptySubstitution!=nil||base.sourcePositiveSubstitution!=nil{return false}
    raw:=rt.MapOf[string,PType]()
    *base=PTypeSubstitutionBase{m:raw,canGeneralise:generalise}
    base.InitSelf(self)
    o:=&sourceEmptyTypeSubstitutionOwner{self,base,scopedSourceDomainMap0,raw,generalise}
    base.sourceEmptySubstitution=o
    // Original constructor require(m.values.forall(...)), then
    // independent assert(isFullyReduced) fresh values view.
    // Actual canonical empty Map means zero value callbacks.
    validTypes:=&sourceEmptyTypeSubstitutionValues{o.map0}
    reduced:=&sourceEmptyTypeSubstitutionValues{o.map0}
    if validTypes.map0!=scopedSourceDomainMap0||reduced.map0!=scopedSourceDomainMap0{return false}
    _,k:=sourceEmptyTypeSubstitutionFields(base);return k
}
func sourceNewTypeSubstitutionIdentity()(PTypeSubstitution,bool){
    // Original companion id = new PTypeSubstitution(Seq()).
    // Auxiliary constructor Seq().toMap yields actual canonical Map0.
    seq:=sourcewriterlist.Nil[rt.Tuple2[string,PType]]()
    if !seq.IsEmpty(){return nil,false}
    return sourceNewEmptyTypeSubstitution(false)
}
func sourceEmptyTypeSubstitutionGet(x *PTypeSubstitutionBase,key string)(sourceoption.Option[PType],bool){
    no:=sourceoption.None[PType]()
    if _,k:=sourceEmptyTypeSubstitutionFields(x);!k{return no,false}
    // Actual EmptyMap.get ignores key and returns canonical None.
    return no,true
}
func sourceEmptyTypeSubstitutionReduced(x *PTypeSubstitutionBase)(bool,bool){
    o,k:=sourceEmptyTypeSubstitutionFields(x);if !k{return false,false}
    // Original same def isFullyReduced re-demands m.values each call.
    values:=&sourceEmptyTypeSubstitutionValues{o.map0}
    return values.map0==scopedSourceDomainMap0,true
}
