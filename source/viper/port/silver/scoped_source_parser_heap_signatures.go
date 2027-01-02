// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1074–1082/1174–1181/1232–1236
// actual source FieldAccess def and Old/IE signature vals.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceParserFieldAccessSignatures(x *PFieldAccess)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    // Original actual idnref.decl Option match before sequential
    // field and receiver valid demands and repeated field type.
    decl,known:=sourceIdnUseDecl(x.FieldIdnref());if !known{return no,false}
    if decl.IsEmpty(){return sourcewriterlist.Nil[PTypeSubstitution](),true}
    f,ok:=decl.Get().(*PFieldDecl)
    if !ok{return sourcewriterlist.Nil[PTypeSubstitution](),true}
    valid,known:=sourceParserSubLeafValid(f.Typ());if !known{return no,false}
    if !valid{return sourcewriterlist.Nil[PTypeSubstitution](),true}
    valid,known=sourceParserSubLeafValid(x.Rcv().Typ());if !known{return no,false}
    if !valid{return sourcewriterlist.Nil[PTypeSubstitution](),true}
    first:=&sourceParserSubBinding{POpAppObj.PArgS(0),TypeHelper.Ref()}
    result:=&sourceParserSubBinding{POpAppObj.PResS(),f.Typ()}
    sig,known:=sourceParserSigMap(first,result);if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
func sourceParserOldSignatures()(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    result:=&sourceParserSubBinding{POpAppObj.PResS(),POpAppObj.PArg(0)}
    sig,known:=sourceParserSigMap(result);if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
func sourceParserInhaleExhaleSignatures()(sourcewriterlist.List[PTypeSubstitution],bool){
    return sourceParserBinarySignatures(sourceParserSigTriple{sourceParserSigBool,sourceParserSigBool,sourceParserSigBool},sourceParserSigTriple{sourceParserSigImpure,sourceParserSigImpure,sourceParserSigImpure})
}

// Actual eager heap operator signature val after retained args.
func sourceParserOtherHeapSignatures(kind int)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    var sig PTypeSubstitution
    var known bool
    switch kind{
    case 6:sig,known=sourceParserUnarySig(func()PType{return TypeHelper.Predicate()},sourceParserSigArg1)
    case 7:sig,known=sourceParserUnarySig(sourceParserSigWand,sourceParserSigArg1)
    case 8:sig,known=sourceParserUnarySig(sourceParserSigImpure,sourceParserSigArg1)
    case 9:sig,known=sourceParserSigMap(&sourceParserSubBinding{POpAppObj.PResS(),TypeHelper.Perm()})
    default:return no,false
    }
    if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
// Original PAccPred signatures val BEFORE args, two independent
// Map varargs complete before each implicit constructor, then List.
func sourceParserAccPredSignatures()(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    first:=&sourceParserSubBinding{POpAppObj.PArgS(0),TypeHelper.Predicate()}
    second:=&sourceParserSubBinding{POpAppObj.PArgS(1),TypeHelper.Perm()}
    result:=&sourceParserSubBinding{POpAppObj.PResS(),TypeHelper.Predicate()}
    a,known:=sourceParserSigMap(first,second,result);if !known{return no,false}
    perm:=&sourceParserSubBinding{POpAppObj.PArgS(1),TypeHelper.Perm()}
    b,known:=sourceParserSigMap(perm,&sourceParserSubBinding{POpAppObj.PResS(),TypeHelper.Impure()});if !known{return no,false}
    return sourcewriterlist.Literal(a,b),true
}
