// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala176–224/361–395/574–605/770–824 actual selected
// primitive and internal leaf type product/supertype and empty
// substitution add; no generic type or free variable admission.
package silver
import "gobra-direct/viper/deps/sourceoption"
type sourceParserTypePair struct{first,second PType}
func sourceParserSimpleTypeTag(t PType)(string,bool){
    if !sourcePNodeOwned(t){return "",false}
    switch t.(type){
    case *PUnknown:return "PUnknown",true
    case *PBoolImpureType:return "PBoolImpureType",true
    case *PBoolWandType:return "PBoolWandType",true
    case *PBoolPredicateType:return "PBoolPredicateType",true
    default:
        r,k:=sourceResolverPrimitive(t);if !k{return "",false}
        return sourceResolverReservedKnown(r)
    }
}
func sourceParserSimpleTypeEqual(a,b PType)(bool,bool){
    x,k:=sourceParserSimpleTypeTag(a);if !k{return false,false}
    y,k:=sourceParserSimpleTypeTag(b);if !k{return false,false}
    if a==b{return true,true}
    if x!=y{return false,true}
    // Selected internal empty products; primitive case class
    // contains actual reserved token product, tags unique.
    if x=="PUnknown"||x=="PBoolImpureType"||x=="PBoolWandType"||x=="PBoolPredicateType"{return true,true}
    return sourceResolverPrimitiveEqual(a,b)
}
func sourceParserSimpleTypeValid(t PType)(bool,bool){
    tag,k:=sourceParserSimpleTypeTag(t)
    return k&&tag!="PUnknown",k
}
func sourceParserSimpleUmbrella(t PType)(sourceoption.Option[PType],bool){
    no:=sourceoption.None[PType]()
    tag,k:=sourceParserSimpleTypeTag(t);if !k{return no,false}
    switch tag{
    case "Bool","PBoolWandType","PBoolPredicateType":
        return sourceoption.Some[PType](TypeHelper.Impure()),true
    case "Rational":return sourceoption.Some[PType](TypeHelper.Perm()),true
    default:return no,true
    }
}
type sourceParserUmbrellaPair struct{a,b sourceoption.Option[PType]}
func sourceParserSimpleSupertype(a,b PType)(sourceoption.Option[PType],bool){
    no:=sourceoption.None[PType]()
    // Actual first case _ if a == b, then selected branch
    // excludes FunctionType; both independent umbrella getters
    // before fresh Tuple2 and matching Option products.
    initial:=&sourceParserTypePair{a,b}
    same,k:=sourceParserSimpleTypeEqual(initial.first,initial.second);if !k{return no,false}
    if same{return sourceoption.Some(a),true}
    au,k:=sourceParserSimpleUmbrella(initial.first);if !k{return no,false}
    bu,k:=sourceParserSimpleUmbrella(initial.second);if !k{return no,false}
    pair:=&sourceParserUmbrellaPair{au,bu}
    if !pair.a.IsEmpty()&&!pair.b.IsEmpty(){
        aValue,bValue:=pair.a.Get(),pair.b.Get()
        same,k:=sourceParserSimpleTypeEqual(aValue,bValue);if !k{return no,false}
        if same{return sourceoption.Some(aValue),true}
    }else if !pair.a.IsEmpty(){
        value:=pair.a.Get()
        same,k:=sourceParserSimpleTypeEqual(value,b);if !k{return no,false}
        if same{return sourceoption.Some(value),true}
    }else if !pair.b.IsEmpty(){
        value:=pair.b.Get()
        same,k:=sourceParserSimpleTypeEqual(a,value);if !k{return no,false}
        if same{return sourceoption.Some(a),true}
    }
    return no,true
}
func sourceParserSimpleSubtype(sub,sup PType)(bool,bool){
    common,k:=sourceParserSimpleSupertype(sub,sup);if !k{return false,false}
    if common.IsEmpty(){return false,true}
    return sourceParserSimpleTypeEqual(common.Get(),sup)
}
type sourceParserSubstitutionEither struct{
    self *sourceParserSubstitutionEither
    left *sourceParserTypePair
    right PTypeSubstitution
}
func sourceParserSubstitutionRight(x PTypeSubstitution)*sourceParserSubstitutionEither{
    e:=&sourceParserSubstitutionEither{right:x};e.self=e;return e
}
func sourceParserSubstitutionLeft(a,b PType)*sourceParserSubstitutionEither{
    e:=&sourceParserSubstitutionEither{left:&sourceParserTypePair{a,b}};e.self=e;return e
}
func(e *sourceParserSubstitutionEither)toOption()(sourceoption.Option[PTypeSubstitution],bool){
    no:=sourceoption.None[PTypeSubstitution]()
    if e==nil||e.self!=e||(e.left==nil)==(e.right==nil){return no,false}
    if e.left!=nil{return no,true}
    return sourceoption.Some(e.right),true
}
func sourceEmptyParserSubstitute(t PType,s PTypeSubstitution)(PType,bool){
    concrete,ok:=s.(*PTypeSubstitutionImpl);if !ok{return nil,false}
    if _,k:=sourceEmptyTypeSubstitutionFields(&concrete.PTypeSubstitutionBase);!k{return nil,false}
    // Exact original primitive/internal leaf substitute returns this.
    if _,k:=sourceParserSimpleTypeTag(t);!k{return nil,false}
    return t,true
}
func sourceEmptyParserSubstitutionAdd(s PTypeSubstitution,a,b PType)(*sourceParserSubstitutionEither,bool){
    concrete,ok:=s.(*PTypeSubstitutionImpl);if !ok{return nil,false}
    o,k:=sourceEmptyTypeSubstitutionFields(&concrete.PTypeSubstitutionBase)
    if !k||o.generalise{return nil,false}
    // Original independent a.substitute then b.substitute, then
    // early equality before commonSupertype and no generalisation.
    as,k:=sourceEmptyParserSubstitute(a,s);if !k{return nil,false}
    bs,k:=sourceEmptyParserSubstitute(b,s);if !k{return nil,false}
    same,k:=sourceParserSimpleTypeEqual(as,bs);if !k{return nil,false}
    if same{return sourceParserSubstitutionRight(s),true}
    sup,k:=sourceParserSimpleSupertype(as,bs);if !k{return nil,false}
    // Original (as,bs) fresh tuple then guarded subtype case.
    pair:=&sourceParserTypePair{as,bs}
    if !sup.IsEmpty(){
        same,k:=sourceParserSimpleTypeEqual(sup.Get(),pair.second);if !k{return nil,false}
        if same{return sourceParserSubstitutionRight(s),true}
    }
    // Selected no free type variable or generic type cases; fresh
    // actual Left payload tuple after the matched pair.
    return sourceParserSubstitutionLeft(pair.first,pair.second),true
}
