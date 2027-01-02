// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala770–824 actual selected source scalar/nullary
// PTypeSubstitution.add (default=this); generic internal default held.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceParserTypeVarMatch(t PType)(sourceoption.Option[string],bool){
    if _,ok:=sourceParserCollectionClass(t);ok{return sourceoption.None[string](),sourceParserSubLeafKnown(t)}
    if d,ok:=t.(*PDomainType);ok{return sourceParserTypeVarUnapply(d)}
    _,known:=sourceParserSimpleTypeTag(t);return sourceoption.None[string](),known
}
func sourceParserSubstitutionAddSelected(s PTypeSubstitution,a,b PType)(*sourceParserSubstitutionEither,bool){
    o,known:=sourceParserSubProductOf(s);if !known{return nil,false}
    // Original independent a.substitute then b.substitute.
    as,known:=sourceParserSelectedSubstitute(a,s);if !known{return nil,false}
    bs,known:=sourceParserSelectedSubstitute(b,s);if !known{return nil,false}
    same,known:=sourceParserSelectedTypeEqual(as,bs);if !known{return nil,false}
    if same{return sourceParserSubstitutionRight(s),true}
    sup,known:=sourceParserSelectedCommon(as,bs,true);if !known{return nil,false}
    if o.generalise{
        generalised:=sourceoption.None[PTypeSubstitution]()
        // Actual two separate extractor matches and fresh Some
        // around each replaced original default; sup.get demanded
        // again by replace only if the guard succeeds.
        nameA,known:=sourceParserTypeVarMatch(a);if !known{return nil,false}
        if !nameA.IsEmpty(){
            name:=nameA.Get()
            if PTypeVar.IsFreePTVName(name)&&!sup.IsEmpty(){
                equal,known:=sourceParserSelectedTypeEqual(sup.Get(),as);if !known{return nil,false}
                if !equal{
                    base:=s;if !generalised.IsEmpty(){base=generalised.Get()}
                    replaced,known:=sourceParserSubstitutionReplace(base,name,sup.Get());if !known{return nil,false}
                    generalised=sourceoption.Some[PTypeSubstitution](replaced)
                }
            }
        }
        nameB,known:=sourceParserTypeVarMatch(b);if !known{return nil,false}
        if !nameB.IsEmpty(){
            name:=nameB.Get()
            if PTypeVar.IsFreePTVName(name)&&!sup.IsEmpty(){
                equal,known:=sourceParserSelectedTypeEqual(sup.Get(),bs);if !known{return nil,false}
                if !equal{
                    base:=s;if !generalised.IsEmpty(){base=generalised.Get()}
                    replaced,known:=sourceParserSubstitutionReplace(base,name,sup.Get());if !known{return nil,false}
                    generalised=sourceoption.Some[PTypeSubstitution](replaced)
                }
            }
        }
        if !generalised.IsEmpty(){return sourceParserSubstitutionRight(generalised.Get()),true}
    }
    // Original fresh (as,bs) after generalisation.
    pair:=&sourceParserTypePair{as,bs}
    if !sup.IsEmpty(){
        same,known:=sourceParserSelectedTypeEqual(sup.Get(),pair.second);if !known{return nil,false}
        if same{return sourceParserSubstitutionRight(s),true}
    }
    if o.generalise&&!sup.IsEmpty(){
        same,known:=sourceParserSelectedTypeEqual(sup.Get(),pair.first);if !known{return nil,false}
        if same{return sourceParserSubstitutionRight(s),true}
    }
    // Original first free type-variable pattern before independent
    // right type-variable pattern and actual substitute insertion.
    left,known:=sourceParserTypeVarMatch(pair.first);if !known{return nil,false}
    if !left.IsEmpty(){
        name:=left.Get()
        if PTypeVar.IsFreePTVName(name){return sourceParserSubstitutionInsert(s,name,pair.second)}
    }
    right,known:=sourceParserTypeVarMatch(pair.second);if !known{return nil,false}
    if !right.IsEmpty(){
        name:=right.Get()
        if PTypeVar.IsFreePTVName(name){return sourceParserSubstitutionInsert(s,name,pair.first)}
    }
    // Actual selected generic same-name branch with default=this,
    // original eager args receiver family and independent fold.
    if aa,ok:=sourceParserGenericClass(pair.first);ok{
        if bb,ok:=sourceParserGenericClass(pair.second);ok&&aa.GenericName()==bb.GenericName(){return sourceParserCollectionAdd(s,aa,bb)}
    }
    return sourceParserSubstitutionLeft(pair.first,pair.second),true
}
