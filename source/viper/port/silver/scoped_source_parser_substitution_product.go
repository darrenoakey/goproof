// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala723 actual positive/empty substitution case product
// and exact compact/CHAMP source Map value operations.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceParserSubProduct struct{
    self PTypeSubstitution
    generalise bool
    positive *sourceParserSubMap
}
func sourceParserSubProductOf(s PTypeSubstitution)(sourceParserSubProduct,bool){
    var no sourceParserSubProduct
    base,known:=sourceParserSubstitutionBaseOf(s);if !known{return no,false}
    if base.sourcePositiveSubstitution!=nil{
        if r,ok:=s.(*PTypeRenaming);ok{if _,known:=sourceParserRenamingFields(r);!known{return no,false}}
        o,known:=sourcePositiveTypeSubstitutionFields(base);if !known{return no,false}
        return sourceParserSubProduct{s,o.generalise,o.mapping},true
    }
    if r,ok:=s.(*PTypeRenaming);ok{if _,known:=sourceParserRenamingFields(r);!known{return no,false}}else if _,ok:=s.(*PTypeSubstitutionImpl);!ok{return no,false}
    o,known:=sourceEmptyTypeSubstitutionFields(base);if !known{return no,false}
    return sourceParserSubProduct{s,o.generalise,nil},true
}
func sourceParserSubLeafHash(t PType)(uint32,bool){
    if _,ok:=sourceParserCollectionClass(t);ok{if !sourceParserSubLeafKnown(t){return 0,false};return sourceParserCollectionHash(t,sourceParserSubLeafHash)}
    if d,ok:=t.(*PDomainType);ok{if !sourceParserSubLeafKnown(t){return 0,false};return sourceParserPopulatedDomainHash(d,sourceParserSubLeafHash)}
    tag,known:=sourceParserSimpleTypeTag(t);if !known{return 0,false}
    switch tag{
    case "PUnknown","PBoolImpureType","PBoolWandType","PBoolPredicateType":
        return scalavalue.ScalaCaseClassValueHash(tag)
    default:return sourceResolverPrimitiveHash(t)
    }
}
func sourceParserSubProductEqual(a,b PTypeSubstitution)(bool,bool){
    aa,known:=sourceParserSubProductOf(a);if !known{return false,false}
    bb,known:=sourceParserSubProductOf(b);if !known{return false,false}
    if aa.self==bb.self{return true,true}
    // Original primitive-first Boolean then Map product.
    if aa.generalise!=bb.generalise{return false,true}
    if aa.positive==bb.positive{return true,true}
    if aa.positive==nil||bb.positive==nil{return false,true}
    return scalachamp.SourceMapValueEqual(aa.positive.source,bb.positive.source,sourceParserSelectedTypeEqual)
}
func sourceParserSubProductHash(s PTypeSubstitution)(uint32,bool){
    o,known:=sourceParserSubProductOf(s);if !known{return 0,false}
    var hs []uint32
    if o.positive!=nil{
        if !scalachamp.SourceMapEachForHash(o.positive.source,func(key uint32,v PType)bool{
            value,known:=sourceParserSubLeafHash(v);if !known{return false}
            tuple,known:=scalavalue.ScalaCaseClassValueHash("Tuple2",key,value);if !known{return false}
            hs=append(hs,tuple);return true
        }){return 0,false}
    }
    var flag uint32=1237;if o.generalise{flag=1231}
    return scalavalue.ScalaCaseClassValueHash("PTypeSubstitution",scalavalue.ScalaMapValueHash(hs),flag)
}
func sourceParserDistinctSubstitutions(v sourcewriterlist.List[PTypeSubstitution])(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    if !v.Known(){return no,false}
    ops,known:=scalachamp.NewOps(sourceParserSubProductHash,sourceParserSubProductEqual,func(a,b PTypeSubstitution)(bool,bool){
        aa,k:=sourceParserSubProductOf(a);if !k{return false,false}
        bb,k:=sourceParserSubProductOf(b);if !k{return false,false}
        return aa.self==bb.self,true
    });if !known{return no,false}
    seen,known:=scalachamp.NewSourceDistinctSet(ops);if !known{return no,false}
    return sourcewriterlist.DistinctQualified(v,seen.Add)
}
