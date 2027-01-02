// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala454–482 actual generated PTypeVar construction,
// fresh source IdnRef and canonical None domain argument.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
func sourceParserTypeVar(name string)*PDomainType{
    // Original first fresh IdnRef(name)(NoPosition,NoPosition),
    // then actual None and independent outer position Tuple2.
    ref:=NewPIdnRef[PTypeDeclaration](name,rt.T2[Position,Position](NoPosition,NoPosition))
    if !sourceInitIdnUse(ref){panic(SourceAnnotationInfoUnavailable{Stage:"actual generated PTypeVar idn"})}
    typ:=newSourceParsedDomainType(ref,sourceoption.None[*sourceParsedDomainTypeGroup](),rt.T2[Position,Position](NoPosition,NoPosition))
    typ.SetKind(TypeVarObj)
    return typ
}
func sourceParserTypeVarUnapply(x *PDomainType)(sourceoption.Option[string],bool){
    no:=sourceoption.None[string]()
    o,known:=sourceParsedDomainTypeFields(x);if !known{return no,false}
    if !x.IsTypeVar(){return no,true}
    return sourceoption.Some(o.domain.Name()),true
}
