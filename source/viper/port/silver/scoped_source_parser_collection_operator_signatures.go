// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAstKeyword.scala390–392/453–456/493–510 actual selected
// collection operator module inference var and signature defs.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
// Actual selected first module demand, original val infVar shared
// by every source collection operator. Existing legacy native
// eager token signature initializers remain compatibility held.
var sourceParserCollectionInferVar rt.Lazy[*PDomainType]
func sourceParserCollectionInfVar()*PDomainType{
    x:=sourceParserCollectionInferVar.Get(func()*PDomainType{return sourceParserTypeVar("#E")})
    if _,known:=sourceParserNullaryDomain(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection inference variable"})}
    return x
}
func sourceParserCollectionBinaryOp(t PReservedString)bool{
    switch t{case AppendObj,Union,Intersection,Setminus,Subset,In:return true;default:return false}
}
func sourceParserCollectionOpRow(kind string,subset bool)(PTypeSubstitution,bool){
    firstKey:=POpAppObj.PArgS(0)
    first,known:=sourceParserMakeCollectionType(kind,sourceParserCollectionInfVar());if !known{return nil,false}
    a:=&sourceParserSubBinding{firstKey,first}
    secondKey:=POpAppObj.PArgS(1)
    second,known:=sourceParserMakeCollectionType(kind,sourceParserCollectionInfVar());if !known{return nil,false}
    b:=&sourceParserSubBinding{secondKey,second}
    resultKey:=POpAppObj.PResS()
    var result PType
    if subset{result=TypeHelper.Bool()}else{result,known=sourceParserMakeCollectionType(kind,sourceParserCollectionInfVar());if !known{return nil,false}}
    return sourceParserSigMap(a,b,&sourceParserSubBinding{resultKey,result})
}
func sourceParserCollectionInRow(kind string)(PTypeSubstitution,bool){
    key:=POpAppObj.PArgS(1)
    var arg PType
    var known bool
    if kind=="Map"{
        arg,known=sourceParserMakeMapType(POpAppObj.PArg(0),sourceParserCollectionInfVar())
    }else{arg,known=sourceParserMakeCollectionType(kind,POpAppObj.PArg(0))}
    if !known{return nil,false}
    a:=&sourceParserSubBinding{key,arg}
    res:=POpAppObj.PResS()
    var value PType
    if kind=="Multiset"{value=TypeHelper.Int()}else{value=TypeHelper.Bool()}
    return sourceParserSigMap(a,&sourceParserSubBinding{res,value})
}
func sourceParserCollectionOperatorSignatures(token PReservedString)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    switch token{
    case AppendObj:
        a,known:=sourceParserCollectionOpRow("Seq",false);if !known{return no,false}
        return sourcewriterlist.Literal(a),true
    case Union,Intersection,Setminus,Subset:
        a,known:=sourceParserCollectionOpRow("Set",token==Subset);if !known{return no,false}
        b,known:=sourceParserCollectionOpRow("Multiset",token==Subset);if !known{return no,false}
        return sourcewriterlist.Literal(a,b),true
    case In:
        a,known:=sourceParserCollectionInRow("Set");if !known{return no,false}
        b,known:=sourceParserCollectionInRow("Seq");if !known{return no,false}
        c,known:=sourceParserCollectionInRow("Multiset");if !known{return no,false}
        d,known:=sourceParserCollectionInRow("Map");if !known{return no,false}
        return sourcewriterlist.Literal(a,b,c,d),true
    default:return no,false
    }
}
