// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1295–1356/1414–1442 actual selected collection
// access operator eager signature vals (Maplet def).
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceParserRangeSeqSignatures()(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    first:=&sourceParserSubBinding{POpAppObj.PArgS(0),TypeHelper.Int()}
    second:=&sourceParserSubBinding{POpAppObj.PArgS(1),TypeHelper.Int()}
    key:=POpAppObj.PResS()
    typ,known:=sourceParserMakeCollectionType("Seq",TypeHelper.Int());if !known{return no,false}
    signature,known:=sourceParserSigMap(first,second,&sourceParserSubBinding{key,typ});if !known{return no,false}
    return sourcewriterlist.Literal(signature),true
}
func sourceParserLookupSignatures(keyType *PDomainType)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    key:=POpAppObj.PArgS(0)
    seq,known:=sourceParserMakeCollectionType("Seq",POpAppObj.PRes());if !known{return no,false}
    a,known:=sourceParserSigMap(&sourceParserSubBinding{key,seq},&sourceParserSubBinding{POpAppObj.PArgS(1),TypeHelper.Int()});if !known{return no,false}
    other:=POpAppObj.PArgS(0)
    m,known:=sourceParserMakeMapType(keyType,POpAppObj.PRes());if !known{return no,false}
    b,known:=sourceParserSigMap(&sourceParserSubBinding{other,m});if !known{return no,false}
    return sourcewriterlist.Literal(a,b),true
}
func sourceParserUpdateSignatures(keyType,elementType *PDomainType)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    first:=POpAppObj.PArgS(0)
    seq,known:=sourceParserMakeCollectionType("Seq",elementType);if !known{return no,false}
    a:=&sourceParserSubBinding{first,seq}
    b:=&sourceParserSubBinding{POpAppObj.PArgS(1),TypeHelper.Int()}
    result:=POpAppObj.PResS()
    out,known:=sourceParserMakeCollectionType("Seq",elementType);if !known{return no,false}
    sig1,known:=sourceParserSigMap(a,b,&sourceParserSubBinding{result,out});if !known{return no,false}
    first=POpAppObj.PArgS(0)
    m,known:=sourceParserMakeMapType(keyType,elementType);if !known{return no,false}
    a=&sourceParserSubBinding{first,m}
    result=POpAppObj.PResS()
    out,known=sourceParserMakeMapType(keyType,elementType);if !known{return no,false}
    sig2,known:=sourceParserSigMap(a,&sourceParserSubBinding{result,out});if !known{return no,false}
    return sourcewriterlist.Literal(sig1,sig2),true
}
func sourceParserSizeSignatures(keyType,elementType *PDomainType)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    var out []PTypeSubstitution
    for _,kind:=range []string{"Seq","Set","Multiset","Map"}{
        key:=POpAppObj.PArgS(0)
        var typ PType
        var known bool
        if kind=="Map"{typ,known=sourceParserMakeMapType(keyType,elementType)}else{typ,known=sourceParserMakeCollectionType(kind,elementType)}
        if !known{return no,false}
        sig,known:=sourceParserSigMap(&sourceParserSubBinding{key,typ},&sourceParserSubBinding{POpAppObj.PResS(),TypeHelper.Int()});if !known{return no,false}
        out=append(out,sig)
    }
    return sourcewriterlist.Literal(out...),true
}
func sourceParserMapletSignatures()(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    key:=POpAppObj.PResS()
    m,known:=sourceParserMakeMapType(POpAppObj.PArg(0),POpAppObj.PArg(1));if !known{return no,false}
    sig,known:=sourceParserSigMap(&sourceParserSubBinding{key,m});if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
func sourceParserMapExtentSignatures(keyType,valueType *PDomainType,domain bool)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    first:=POpAppObj.PArgS(0)
    m,known:=sourceParserMakeMapType(keyType,valueType);if !known{return no,false}
    a:=&sourceParserSubBinding{first,m}
    res:=POpAppObj.PResS()
    element:=valueType;if domain{element=keyType}
    typ,known:=sourceParserMakeCollectionType("Set",element);if !known{return no,false}
    sig,known:=sourceParserSigMap(a,&sourceParserSubBinding{res,typ});if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
