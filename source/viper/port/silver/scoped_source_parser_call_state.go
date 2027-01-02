// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala930–982 actual PCall trait deque and mutable fields.
// Dynamic args and signatures remain def, no eager source demand.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourceParserCallState struct{
    self *PCall
    extra scalachamp.Set[*PDomainType]
    nativeExtra rt.Set[*PDomainType]
    renaming sourceoption.Option[*PTypeRenaming]
    domainSub sourceoption.Option[PTypeSubstitution]
    invalid bool
}
func sourceBindParserCallOp(x *PCall)bool{
    if _,known:=sourcePCallFields(x);!known{return false}
    m:=&x.POpAppMixin
    if m.sourceOp!=nil||m.typeSubstitutions_==nil||!m.typeSubstitutions_.IsEmpty()||x.sourceCallState!=nil{return false}
    // Trait initial state precedes actual subclass mutable empty Set,
    // first canonical None and independent canonical None.
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    extra,known:=sourceParserOpEmptyExtra();if !known{return false}
    x.extraLocalTypeVariables_=rt.EmptySet[*PDomainType]()
    renaming:=sourceoption.None[*PTypeRenaming]()
    x.domainTypeRenaming=rt.None[*PTypeRenaming]()
    domain:=sourceoption.None[PTypeSubstitution]()
    x.domainSubstitution=rt.None[PTypeSubstitution]()
    x.sourceCallState=&sourceParserCallState{self:x,extra:extra,nativeExtra:x.extraLocalTypeVariables_,renaming:renaming,domainSub:domain}
    m.sourceOp=&sourceParserOpOwner{self:x,mixin:m,kind:10,deque:deque,native:m.typeSubstitutions_}
    return true
}
func sourceParserCallStateFields(x *PCall)(*sourceParserCallState,bool){
    if _,known:=sourcePCallFields(x);!known||x.sourceCallState==nil{return nil,false}
    s:=x.sourceCallState
    if s.self!=x||s.invalid||!s.extra.Valid()||s.nativeExtra!=x.extraLocalTypeVariables_||!sourcePDelimitedOptionMatches(x.domainTypeRenaming,s.renaming)||!sourcePDelimitedOptionMatches(x.domainSubstitution,s.domainSub){return nil,false}
    if !s.extra.Each(func(t *PDomainType)bool{
        if _,known:=sourceParserNullaryDomain(t);!known{return false};return t.IsTypeVar()
    }){return nil,false}
    if s.renaming.IsDefined(){if _,known:=sourceParserRenamingFields(s.renaming.Get());!known{return nil,false}}
    if s.domainSub.IsDefined(){if _,known:=sourceParserSubProductOf(s.domainSub.Get());!known{return nil,false}}
    return s,true
}
func sourceParserCallSetRenaming(x *PCall,v sourceoption.Option[*PTypeRenaming])bool{
    s,known:=sourceParserCallStateFields(x);if !known||!v.Known(){return false}
    if v.IsDefined(){if _,known:=sourceParserRenamingFields(v.Get());!known{return false}}
    s.renaming=v
    x.domainTypeRenaming=sourcePDelimitedProjection(v)
    return true
}
func sourceParserCallSetExtra(x *PCall,v scalachamp.Set[*PDomainType])bool{
    s,known:=sourceParserCallStateFields(x);if !known||!v.Valid(){return false}
    raw:=rt.EmptySet[*PDomainType]()
    if !v.Each(func(t *PDomainType)bool{
        if _,known:=sourceParserNullaryDomain(t);!known||!t.IsTypeVar(){return false}
        raw=raw.Plus(t);return true
    }){return false}
    s.extra=v
    s.nativeExtra=raw
    x.extraLocalTypeVariables_=raw
    return true
}
func sourceParserCallSetDomainSub(x *PCall,v sourceoption.Option[PTypeSubstitution])bool{
    s,known:=sourceParserCallStateFields(x);if !known||!v.Known(){return false}
    if v.IsDefined(){if _,known:=sourceParserSubProductOf(v.Get());!known{return false}}
    s.domainSub=v
    x.domainSubstitution=sourcePDelimitedProjection(v)
    return true
}
