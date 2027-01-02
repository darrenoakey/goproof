// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1316–1328 actual PSeqSlice eager signatures,
// independent Map literals and exact ++ before implicit constructor.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceParserSliceOptionPair struct{s,e sourceoption.Option[PExp]}
func sourceParserSeqSliceSignatures(element *PDomainType,s,e sourceoption.Option[PExp])(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    if !s.Known()||!e.Known(){return no,false}
    key:=POpAppObj.PArgS(0)
    first,known:=sourceParserMakeCollectionType("Seq",element);if !known{return no,false}
    a:=&sourceParserSubBinding{key,first}
    res:=POpAppObj.PResS()
    second,known:=sourceParserMakeCollectionType("Seq",element);if !known{return no,false}
    left,known:=sourceNewParserSubMap(sourcewriterlist.Literal(a,&sourceParserSubBinding{res,second}));if !known{return no,false}
    // Only after entire first Map literal, actual fresh Tuple2 of
    // source Options and match, then independent second Map.
    pair:=&sourceParserSliceOptionPair{s,e}
    var bindings sourcewriterlist.List[*sourceParserSubBinding]
    switch{
    case pair.s.IsDefined()&&pair.e.IsDefined():
        first:=&sourceParserSubBinding{POpAppObj.PArgS(1),TypeHelper.Int()}
        second:=&sourceParserSubBinding{POpAppObj.PArgS(2),TypeHelper.Int()}
        bindings=sourcewriterlist.Literal(first,second)
    case pair.s.IsDefined()||pair.e.IsDefined():
        bindings=sourcewriterlist.Literal(&sourceParserSubBinding{POpAppObj.PArgS(1),TypeHelper.Int()})
    default:bindings=sourcewriterlist.Nil[*sourceParserSubBinding]()
    }
    right,known:=sourceNewParserSubMap(bindings);if !known{return no,false}
    combined,_,known:=scalachamp.MapConcat(left.source,right.source);if !known{return no,false}
    owner:=&sourceParserSubMap{source:combined};owner.self=owner
    sig,known:=sourceNewParserTypeSubstitution(owner,false);if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
