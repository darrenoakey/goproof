// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAstKeyword.scala353–466 and ParseAst.scala1024–1033
// actual selected scalar signature defs and conditional val.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceParserSigType func()PType
func sourceParserSigInt()PType{return TypeHelper.Int()}
func sourceParserSigPerm()PType{return TypeHelper.Perm()}
func sourceParserSigBool()PType{return TypeHelper.Bool()}
func sourceParserSigImpure()PType{return TypeHelper.Impure()}
func sourceParserSigWand()PType{return TypeHelper.Wand()}
func sourceParserSigArg0()PType{return POpAppObj.PArg(0)}
func sourceParserSigArg1()PType{return POpAppObj.PArg(1)}
func sourceParserSigMap(entries ...*sourceParserSubBinding)(PTypeSubstitution,bool){
    // Actual source Map varargs List after all fresh arrow tuples,
    // then implicit new PTypeSubstitution(Map) before next signature.
    m,known:=sourceNewParserSubMap(sourcewriterlist.Literal(entries...));if !known{return nil,false}
    return sourceNewParserTypeSubstitution(m,false)
}
func sourceParserBinarySig(a,b,r sourceParserSigType)(PTypeSubstitution,bool){
    first:=&sourceParserSubBinding{POpAppObj.PArgS(0),a()}
    second:=&sourceParserSubBinding{POpAppObj.PArgS(1),b()}
    result:=&sourceParserSubBinding{POpAppObj.PResS(),r()}
    return sourceParserSigMap(first,second,result)
}
func sourceParserUnarySig(a,r sourceParserSigType)(PTypeSubstitution,bool){
    first:=&sourceParserSubBinding{POpAppObj.PArgS(0),a()}
    result:=&sourceParserSubBinding{POpAppObj.PResS(),r()}
    return sourceParserSigMap(first,result)
}
func sourceParserEqualitySig()(PTypeSubstitution,bool){
    second:=&sourceParserSubBinding{POpAppObj.PArgS(1),sourceParserSigArg0()}
    result:=&sourceParserSubBinding{POpAppObj.PResS(),TypeHelper.Bool()}
    return sourceParserSigMap(second,result)
}
func sourceParserConditionalSignatures()(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    first:=&sourceParserSubBinding{POpAppObj.PArgS(0),TypeHelper.Bool()}
    third:=&sourceParserSubBinding{POpAppObj.PArgS(2),sourceParserSigArg1()}
    result:=&sourceParserSubBinding{POpAppObj.PResS(),sourceParserSigArg1()}
    signature,known:=sourceParserSigMap(first,third,result);if !known{return no,false}
    return sourcewriterlist.Literal(signature),true
}
type sourceParserSigTriple struct{a,b,r sourceParserSigType}
func sourceParserBinarySignatures(rows ...sourceParserSigTriple)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    var built []PTypeSubstitution
    // Actual all Map/apply arguments before fresh outer List.
    for _,row:=range rows{
        signature,known:=sourceParserBinarySig(row.a,row.b,row.r);if !known{return no,false}
        built=append(built,signature)
    }
    return sourcewriterlist.Literal(built...),true
}
func sourceParserOperatorSignatures(token PReservedString)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    i,p,b,imp,w:=sourceParserSigInt,sourceParserSigPerm,sourceParserSigBool,sourceParserSigImpure,sourceParserSigWand
    switch token{
    case PlusObj,PSymOp_MinusObj:
        return sourceParserBinarySignatures(sourceParserSigTriple{p,p,p},sourceParserSigTriple{i,i,i})
    case ArithDiv,ModObj:
        return sourceParserBinarySignatures(sourceParserSigTriple{i,i,i})
    case Le,Ge,Lt,Gt:
        return sourceParserBinarySignatures(sourceParserSigTriple{p,p,b},sourceParserSigTriple{i,i,b})
    case OrOr,Iff:
        return sourceParserBinarySignatures(sourceParserSigTriple{b,b,b})
    case EqEq,Ne:
        sig,known:=sourceParserEqualitySig();if !known{return no,false}
        return sourcewriterlist.Literal(sig),true
    case WandObj:
        return sourceParserBinarySignatures(sourceParserSigTriple{imp,imp,w})
    case AndAnd:
        return sourceParserBinarySignatures(sourceParserSigTriple{b,b,b},sourceParserSigTriple{imp,imp,imp})
    case ImpliesObj:
        return sourceParserBinarySignatures(sourceParserSigTriple{b,b,b},sourceParserSigTriple{b,imp,imp})
    case MulObj:
        return sourceParserBinarySignatures(sourceParserSigTriple{p,p,p},sourceParserSigTriple{i,p,p},sourceParserSigTriple{p,i,p},sourceParserSigTriple{i,i,i})
    case DivObj:
        return sourceParserBinarySignatures(sourceParserSigTriple{p,p,p},sourceParserSigTriple{p,i,p},sourceParserSigTriple{i,i,p},sourceParserSigTriple{i,i,i})
    case Neg:
        first,known:=sourceParserUnarySig(p,p);if !known{return no,false}
        second,known:=sourceParserUnarySig(i,i);if !known{return no,false}
        return sourcewriterlist.Literal(first,second),true
    case NotObj:
        sig,known:=sourceParserUnarySig(b,b);if !known{return no,false}
        return sourcewriterlist.Literal(sig),true
    default:return no,false
    }
}
