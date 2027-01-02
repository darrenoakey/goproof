// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala673–714 selected actual internal substitution owner,
// default empty generalising map, insert/add/collapse.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
)
type sourceParserInternalOwner struct{
    self *PTypeSubstitutionInternal
    m,added PTypeSubstitution
}
type sourceParserInternalEither struct{
    self *sourceParserInternalEither
    left *sourceParserTypePair
    right *PTypeSubstitutionInternal
}
func sourceParserInternalRight(x *PTypeSubstitutionInternal)*sourceParserInternalEither{
    e:=&sourceParserInternalEither{right:x};e.self=e;return e
}
func sourceParserInternalLeft(p *sourceParserTypePair)*sourceParserInternalEither{
    e:=&sourceParserInternalEither{left:p};e.self=e;return e
}
func(e *sourceParserInternalEither)known()bool{return e!=nil&&e.self==e&&(e.left==nil)!=(e.right==nil)}
func(e *sourceParserInternalEither)toOption()(sourceoption.Option[*PTypeSubstitutionInternal],bool){
    no:=sourceoption.None[*PTypeSubstitutionInternal]()
    if !e.known(){return no,false}
    if e.left!=nil{return no,true}
    return sourceoption.Some(e.right),true
}
func sourceParserInternalFields(x *PTypeSubstitutionInternal)(*sourceParserInternalOwner,bool){
    if x==nil||x.sourceInternal==nil{return nil,false}
    o:=x.sourceInternal
    if o.self!=x||o.m!=x.m||o.added!=x.added{return nil,false}
    _,known:=sourceParserSubProductOf(o.m);if !known{return nil,false}
    _,known=sourceParserSubProductOf(o.added);if !known{return nil,false}
    return o,!o.m.CanGeneralise()&&o.added.CanGeneralise()
}
func sourceNewParserInternal(m,added PTypeSubstitution)(*PTypeSubstitutionInternal,bool){
    if _,known:=sourceParserSubProductOf(m);!known{return nil,false}
    if _,known:=sourceParserSubProductOf(added);!known{return nil,false}
    x:=&PTypeSubstitutionInternal{m:m,added:added}
    // Actual original require after constructor fields.
    if m.CanGeneralise()||!added.CanGeneralise(){return nil,false}
    x.sourceInternal=&sourceParserInternalOwner{x,m,added}
    return x,true
}
func sourceNewParserInternalDefault(m PTypeSubstitution)(*PTypeSubstitutionInternal,bool){
    // Source default argument fresh PTypeSubstitution(Map(),true),
    // not the canonical id substitution.
    added,known:=sourceNewEmptyTypeSubstitution(true);if !known{return nil,false}
    return sourceNewParserInternal(m,added)
}
func sourceParserInternalInsert(x *PTypeSubstitutionInternal,name string,t PType)(*sourceParserInternalEither,bool){
    o,known:=sourceParserInternalFields(x);if !known{return nil,false}
    // Actual added.add(name,t) builds fresh PTypeVar(name).
    next,known:=sourceParserSubstitutionAddSelected(o.added,sourceParserTypeVar(name),t);if !known{return nil,false}
    first,known:=next.toOption();if !known{return nil,false}
    if !first.IsEmpty(){
        // Original repeated newAdded.toOption.get, fresh Some.
        again,known:=next.toOption();if !known||again.IsEmpty(){return nil,false}
        result,known:=sourceNewParserInternal(o.m,again.Get());if !known{return nil,false}
        return sourceParserInternalRight(result),true
    }
    // Original swap makes a fresh Right of the retained left tuple,
    // then toOption fresh Some, then fresh outer Left same tuple.
    swapped:=&sourceParserInternalSwap{right:next.left}
    if swapped.right==nil{return nil,false}
    option:=sourceoption.Some(swapped.right)
    return sourceParserInternalLeft(option.Get()),true
}
type sourceParserInternalSwap struct{right *sourceParserTypePair}
func sourceParserInternalAdd(x *PTypeSubstitutionInternal,a,b PType)(*sourceParserInternalEither,bool){
    o,known:=sourceParserInternalFields(x);if !known{return nil,false}
    // Original internal m.add(a,b,default=this). m is always
    // non-generalising (constructor require); default is internal.
    as,known:=sourceParserSelectedSubstitute(a,o.m);if !known{return nil,false}
    bs,known:=sourceParserSelectedSubstitute(b,o.m);if !known{return nil,false}
    same,known:=sourceParserSelectedTypeEqual(as,bs);if !known{return nil,false}
    if same{return sourceParserInternalRight(x),true}
    sup,known:=sourceParserSelectedCommon(as,bs,true);if !known{return nil,false}
    pair:=&sourceParserTypePair{as,bs}
    if !sup.IsEmpty(){
        same,known:=sourceParserSelectedTypeEqual(sup.Get(),pair.second);if !known{return nil,false}
        if same{return sourceParserInternalRight(x),true}
    }
    left,known:=sourceParserTypeVarMatch(pair.first);if !known{return nil,false}
    if !left.IsEmpty(){
        name:=left.Get();if PTypeVar.IsFreePTVName(name){return sourceParserInternalInsert(x,name,pair.second)}
    }
    right,known:=sourceParserTypeVarMatch(pair.second);if !known{return nil,false}
    if !right.IsEmpty(){
        name:=right.Get();if PTypeVar.IsFreePTVName(name){return sourceParserInternalInsert(x,name,pair.first)}
    }
    // Actual selected same-name generic branch with internal default,
    // distinct from plain substitution default.
    if a,ok:=sourceParserGenericClass(pair.first);ok{
        if b,ok:=sourceParserGenericClass(pair.second);ok&&a.GenericName()==b.GenericName(){return sourceParserInternalCollectionAdd(x,a,b)}
    }
    return sourceParserInternalLeft(&sourceParserTypePair{pair.first,pair.second}),true
}
func sourceParserInternalCollapse(x *PTypeSubstitutionInternal)(PTypeSubstitution,bool){
    o,known:=sourceParserInternalFields(x);if !known{return nil,false}
    added,known:=sourceParserSubProductOf(o.added);if !known{return nil,false}
    s:=o.m
    if added.positive==nil{return s,true}
    if !added.positive.source.Each(func(e scalachamp.MapEntry[string,PType])bool{
        // Original foldLeft fresh actual entry tuple, original
        // accumulator s held independently across both demands.
        entry:=&sourceParserSubBinding{e.Key,e.Value}
        substituted,known:=sourceParserSubstitutionSubstitute(s,entry.key,entry.value);if !known{return false}
        value,known:=sourceParserSelectedSubstitute(entry.value,s);if !known{return false}
        result,known:=sourceParserSubstitutionInsert(substituted,entry.key,value);if !known{return false}
        option,known:=result.toOption();if !known||option.IsEmpty(){return false}
        s=option.Get();return true
    }){return nil,false}
    return s,true
}
