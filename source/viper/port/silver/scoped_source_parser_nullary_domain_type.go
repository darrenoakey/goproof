// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala270,361–441 actual selected nullary PDomainType
// first-list product and kind/free-variable demands.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourceoption"
)
func sourceParserNullaryDomain(t *PDomainType)(*sourceParsedDomainTypeOwner,bool){
    o,known:=sourceParsedDomainTypeFields(t);if !known||!o.args.IsEmpty(){return nil,false}
    arguments,known:=sourceParsedDomainTypeEager(t,false);if !known||!arguments.IsEmpty(){return nil,false}
    sub,known:=sourceParsedDomainTypeEager(t,true);if !known||!sub.IsEmpty(){return nil,false}
    if !sourcePNodeOwned(o.domain)||!utf8.ValidString(o.domain.Name()){return nil,false}
    return o,true
}
func sourceParserNullaryDomainEqual(a,b *PDomainType)(bool,bool){
    aa,known:=sourceParserNullaryDomain(a);if !known{return false,false}
    bb,known:=sourceParserNullaryDomain(b);if !known{return false,false}
    if a==b{return true,true}
    // Original case class first-list domain PIdnRef(name) then
    // args Option; kind and implicit ClassTag/metadata excluded.
    if aa.domain!=bb.domain&&aa.domain.Name()!=bb.domain.Name(){return false,true}
    return sourceoption.Same(aa.args,bb.args),true
}
func sourceParserNullaryDomainHash(t *PDomainType)(uint32,bool){
    o,known:=sourceParserNullaryDomain(t);if !known{return 0,false}
    name,known:=scalavalue.ScalaUTF16StringHash(o.domain.Name());if !known{return 0,false}
    ref,known:=scalavalue.ScalaCaseClassValueHash("PIdnRef",name);if !known{return 0,false}
    none,known:=scalavalue.ScalaCaseClassValueHash("None");if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("PDomainType",ref,none)
}
func sourceParserNullaryDomainValid(t *PDomainType)(bool,bool){
    if _,known:=sourceParserNullaryDomain(t);!known{return false,false}
    if !(t.IsTypeVar()||t.Kind()==DomainObj||t.Kind()==Undeclared){return false,true}
    args,known:=sourceParsedDomainTypeArgs(t);if !known{return false,false}
    return args.IsEmpty(),true // actual Nil.forall has no callback
}
func sourceParserNullaryDomainGround(t *PDomainType)(bool,bool){
    if _,known:=sourceParserNullaryDomain(t);!known{return false,false}
    args,known:=sourceParsedDomainTypeArgs(t);if !known||!args.IsEmpty(){return false,false}
    if !t.IsTypeVar(){return true,true}
    return !PTypeVar.IsFreePTVName(t.Domain().Name()),true
}
func sourceParserNullaryDomainFreeName(t *PDomainType)(sourceoption.Option[string],bool){
    no:=sourceoption.None[string]()
    if _,known:=sourceParserNullaryDomain(t);!known{return no,false}
    if t.IsTypeVar()&&PTypeVar.IsFreePTVName(t.Domain().Name()){
        return sourceoption.Some(t.GenericName()),true
    }
    return no,true
}
