// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala185–224 actual selected function-type product,
// shorter strict zip and common (co/contra-variant) type operations.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceParserSelectedTypeKnown(t PType)bool{
    if _,ok:=sourceParserCollectionClass(t);ok{return sourceParserSubLeafKnown(t)}
    if f,ok:=t.(*PFunctionType);ok{_,known:=sourceParsedFunctionTypeFields(f);return known}
    if _,ok:=t.(*PDomainType);ok{return sourceParserSubLeafKnown(t)}
    _,known:=sourceParserSimpleTypeTag(t);return known
}
func sourceParserSelectedTypeEqual(a,b PType)(bool,bool){
    if !sourceParserSelectedTypeKnown(a)||!sourceParserSelectedTypeKnown(b){return false,false}
    _,ac:=sourceParserCollectionClass(a);_,bc:=sourceParserCollectionClass(b)
    if ac!=bc{return false,true}
    if ac{return sourceParserCollectionEqual(a,b,sourceParserSelectedTypeEqual)}
    af,afn:=a.(*PFunctionType);bf,bfn:=b.(*PFunctionType)
    if afn!=bfn{return false,true}
    if !afn{
        ad,adn:=a.(*PDomainType);bd,bdn:=b.(*PDomainType)
        if adn!=bdn{return false,true}
        if adn{return sourceParserPopulatedDomainEqual(ad,bd,sourceParserSelectedTypeEqual)}
        return sourceParserSimpleTypeEqual(a,b)
    }
    aa,known:=sourceParsedFunctionTypeFields(af);if !known{return false,false}
    bb,known:=sourceParsedFunctionTypeFields(bf);if !known{return false,false}
    if af==bf{return true,true}
    same,known:=sourcewriterlist.Equal(aa.args,bb.args,sourceParserSelectedTypeEqual);if !known||!same{return same,known}
    return sourceParserSelectedTypeEqual(aa.result,bb.result)
}
func sourceParserSelectedUmbrella(t PType)(sourceoption.Option[PType],bool){
    if _,ok:=sourceParserCollectionClass(t);ok{return sourceoption.None[PType](),sourceParserSubLeafKnown(t)}
    if f,ok:=t.(*PFunctionType);ok{
        _,known:=sourceParsedFunctionTypeFields(f);return sourceoption.None[PType](),known
    }
    if _,ok:=t.(*PDomainType);ok{return sourceoption.None[PType](),sourceParserSubLeafKnown(t)}
    return sourceParserSimpleUmbrella(t)
}
type sourceParserFunctionCommonGuard struct{all bool;res sourceoption.Option[PType]}
func sourceParserSelectedCommon(a,b PType,super bool)(sourceoption.Option[PType],bool){
    no:=sourceoption.None[PType]()
    // Actual initial tuple then first stable equality guard.
    initial:=&sourceParserTypePair{a,b}
    same,known:=sourceParserSelectedTypeEqual(initial.first,initial.second);if !known{return no,false}
    if same{return sourceoption.Some(a),true}
    af,afn:=a.(*PFunctionType);bf,bfn:=b.(*PFunctionType)
    if afn&&bfn{
        aa,known:=sourceParsedFunctionTypeFields(af);if !known{return no,false}
        bb,known:=sourceParsedFunctionTypeFields(bf);if !known{return no,false}
        if aa.args.Len()==bb.args.Len(){
            zipped:=sourcewriterlist.ZipWith(aa.args,bb.args,func(a,b PType)*sourceParserTypePair{return &sourceParserTypePair{a,b}})
            args,known:=sourcewriterlist.MapQualified(zipped,func(p *sourceParserTypePair)(sourceoption.Option[PType],bool){
                return sourceParserSelectedCommon(p.first,p.second,!super)
            });if !known{return no,false}
            // Original both tuple members always evaluated, even
            // when argument Option is None.
            all:=sourcewriterlist.Forall(args,func(o sourceoption.Option[PType])bool{return !o.IsEmpty()})
            res,known:=sourceParserSelectedCommon(aa.result,bb.result,super);if !known{return no,false}
            guard:=&sourceParserFunctionCommonGuard{all,res}
            if !guard.all||guard.res.IsEmpty(){return no,true}
            actual:=sourcewriterlist.Map(args,func(o sourceoption.Option[PType])PType{return o.Get()})
            f,known:=newSourceParsedFunctionType(actual,guard.res.Get());if !known{return no,false}
            return sourceoption.Some[PType](f),true
        }
    }
    au,known:=sourceParserSelectedUmbrella(a);if !known{return no,false}
    bu,known:=sourceParserSelectedUmbrella(b);if !known{return no,false}
    pair:=&sourceParserUmbrellaPair{au,bu}
    if !pair.a.IsEmpty()&&!pair.b.IsEmpty(){
        if !super{return no,true}
        left,right:=pair.a.Get(),pair.b.Get()
        same,known:=sourceParserSelectedTypeEqual(left,right);if !known{return no,false}
        if same{return sourceoption.Some(left),true}
    }else if !pair.a.IsEmpty(){
        v:=pair.a.Get()
        same,known:=sourceParserSelectedTypeEqual(v,b);if !known{return no,false}
        if same{if super{return sourceoption.Some(v),true};return sourceoption.Some(a),true}
    }else if !pair.b.IsEmpty(){
        v:=pair.b.Get()
        same,known:=sourceParserSelectedTypeEqual(a,v);if !known{return no,false}
        if same{if super{return sourceoption.Some(a),true};return sourceoption.Some(b),true}
    }
    return no,true
}
