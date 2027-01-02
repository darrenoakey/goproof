// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala178–183/517–552 actual selected type factories and
// copy/update/substitution source constructor chronology.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
func sourceParserMakeCollectionType(kind string,typ PType)(PType,bool){
    if !sourcePNodeOwned(typ){return nil,false}
    // Original actual implied keyword, independent implied brackets,
    // then source constructor with NoPosition tuple.
    var token PReservedString
    switch kind{
    case "Seq":token=Seq
    case "Set":token=Set
    case "Multiset":token=Multiset
    default:return nil,false
    }
    keyword:=PReservedObj.Implied(token)
    g:=PGroupedObj.ImpliedBracket(typ)
    pos:=rt.T2[Position,Position](NoPosition,NoPosition)
    switch kind{
    case "Seq":return sourceNewPSeqType(keyword,g,pos),true
    case "Set":return sourceNewPSetType(keyword,g,pos),true
    default:return sourceNewPMultisetType(keyword,g,pos),true
    }
}
func sourceParserMakeMapType(key,value PType)(PType,bool){
    if !sourcePNodeOwned(key)||!sourcePNodeOwned(value){return nil,false}
    keyword:=PReservedObj.Implied(Map)
    pair:=NewPPairArgument(key,PReservedObj.Implied(Comma),value,rt.T2[Position,Position](NoPosition,NoPosition))
    group:=PGroupedObj.ImpliedBracket(pair)
    return sourceNewPMapType(keyword,group,rt.T2[Position,Position](NoPosition,NoPosition)),true
}
func sourceParserCollectionUpdate(t PGenericType,replacement PType)(PGenericType,bool){
    o,known:=sourceParserCollectionFields(t);if !known||!sourcePNodeOwned(replacement){return nil,false}
    g,ok:=o.group.(*PGrouped[PType]);if !ok{return nil,false}
    // Named copy argument actual grouped update before independent
    // original first-list default keyword getter and position.
    updated:=NewPGrouped(g.L(),replacement,g.R(),g.Pos())
    switch x:=t.(type){
    case *PSeqType:return sourceNewPSeqType(x.Seq(),updated,x.Pos()),true
    case *PSetType:return sourceNewPSetType(x.Set(),updated,x.Pos()),true
    case *PMultisetType:return sourceNewPMultisetType(x.Multiset(),updated,x.Pos()),true
    default:return nil,false
    }
}
func sourceParserCollectionSubstitute(t PGenericType,s PTypeSubstitution,subst func(PType,PTypeSubstitution)(PType,bool))(PType,bool){
    if _,known:=sourceParserCollectionFields(t);!known{return nil,false}
    switch x:=t.(type){
    case *PSeqType,*PSetType,*PMultisetType:
        c,ok:=t.(PGenericCollectionType);if !ok{return nil,false}
        value,known:=subst(c.ElementType().Inner(),s);if !known{return nil,false}
        updated,known:=sourceParserCollectionUpdate(t,value)
        return updated,known
    case *PMapType:
        // Actual typ.update receiver before first pair argument.
        group:=x.Typ()
        key,known:=subst(x.KeyType(),s);if !known{return nil,false}
        comma:=x.Typ().Inner().C()
        value,known:=subst(x.ValueType(),s);if !known{return nil,false}
        pos:=x.Typ().Inner().Pos()
        pair:=NewPPairArgument(key,comma,value,pos)
        updated:=NewPGrouped(group.L(),pair,group.R(),group.Pos())
        return sourceNewPMapType(x.Map(),updated,x.Pos()),true
    default:return nil,false
    }
}
func sourceParserCollectionWithArgs(t PGenericType,args sourcewriterlist.List[PType])(PGenericType,bool){
    if _,known:=sourceParserCollectionFields(t);!known||!args.Known(){return nil,false}
    switch x:=t.(type){
    case *PSeqType,*PSetType,*PMultisetType:
        // Actual head, original empty-head error via lower List.
        return sourceParserCollectionUpdate(t,sourcewriterlist.Head(args))
    case *PMapType:
        group:=x.Typ()
        key,known:=sourcewriterlist.At(args,0);if !known{return nil,false}
        comma:=x.Typ().Inner().C()
        value,known:=sourcewriterlist.At(args,1);if !known{return nil,false}
        pos:=x.Typ().Inner().Pos()
        pair:=NewPPairArgument(key,comma,value,pos)
        updated:=NewPGrouped(group.L(),pair,group.R(),group.Pos())
        return sourceNewPMapType(x.Map(),updated,x.Pos()),true
    default:return nil,false
    }
}
