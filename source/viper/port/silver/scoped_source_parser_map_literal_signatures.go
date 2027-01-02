// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1376–1410 actual selected map literal type getters,
// empty extra Set collect and explicit Range signature def.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
type sourceParserMapAnnotation = sourceoption.Option[*PGrouped[*PPairArgument[PType,PType]]]
func sourceParserEmptyMapComponent(annot sourceParserMapAnnotation,key bool)(PType,bool){
    if !annot.Known(){return nil,false}
    mapped:=sourceoption.None[PType]()
    if annot.IsDefined(){
        g:=annot.Get();if !sourcePNodeOwned(g)||!sourcePNodeOwned(g.Inner()){return nil,false}
        var t PType
        if key{t=g.Inner().First()}else{t=g.Inner().Second()}
        mapped=sourceoption.Some(t)
    }
    if mapped.IsDefined(){return mapped.Get(),true}
    name:="#E";if key{name="#K"}
    return sourceParserTypeVar(name),true
}
func sourceParserEmptyMapExplicit(annot sourceParserMapAnnotation)(sourceoption.Option[*sourceParserTypePair],bool){
    no:=sourceoption.None[*sourceParserTypePair]()
    if !annot.Known(){return no,false}
    if annot.IsEmpty(){return no,true}
    g:=annot.Get();if !sourcePNodeOwned(g)||!sourcePNodeOwned(g.Inner()){return no,false}
    // Actual independent inner getters then fresh Tuple2 and Some.
    return sourceoption.Some(&sourceParserTypePair{g.Inner().First(),g.Inner().Second()}),true
}
func sourceParserLiteralMapType(key,value PType)(PType,bool){
    if !sourcePNodeOwned(key)||!sourcePNodeOwned(value){return nil,false}
    if _,unknown:=key.(*PUnknown);unknown{return NewPUnknown(),true}
    if _,unknown:=value.(*PUnknown);unknown{return NewPUnknown(),true}
    return sourceParserMakeMapType(key,value)
}
func sourceParserEmptyMapExtra(annot sourceParserMapAnnotation)(scalachamp.Set[*PDomainType],bool){
    var no scalachamp.Set[*PDomainType]
    // Actual both independent pKeyType and pValueType demands
    // before original Set varargs and collect.
    key,known:=sourceParserEmptyMapComponent(annot,true);if !known{return no,false}
    value,known:=sourceParserEmptyMapComponent(annot,false);if !known{return no,false}
    args:=sourcewriterlist.Literal(key,value)
    ops,known:=scalachamp.NewOps(sourceParserSubLeafHash,sourceParserSelectedTypeEqual,func(a,b PType)(bool,bool){
        if !sourceParserSubLeafKnown(a)||!sourceParserSubLeafKnown(b){return false,false};return a==b,true
    });if !known{return no,false}
    builder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{return no,false}
    if !sourcewriterlist.Forall(args,builder.Add){return no,false}
    // Actual Set.collect of domain type variable after Set complete.
    out,known:=scalachamp.NewBuilder(sourceParserOpTypeSetOps,scalachamp.SetFactory);if !known{return no,false}
    if !builder.Result().Each(func(t PType)bool{
        if d,ok:=t.(*PDomainType);ok&&d.IsTypeVar(){return out.Add(d)}
        return true
    }){return no,false}
    return out.Result(),true
}
func sourceParserEmptyMapSignatures(annot sourceParserMapAnnotation)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    res:=POpAppObj.PResS()
    key,known:=sourceParserEmptyMapComponent(annot,true);if !known{return no,false}
    value,known:=sourceParserEmptyMapComponent(annot,false);if !known{return no,false}
    typ,known:=sourceParserLiteralMapType(key,value);if !known{return no,false}
    sig,known:=sourceParserSigMap(&sourceParserSubBinding{res,typ});if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
func sourceParserExplicitMapSignatures(group *PGrouped[*PDelimited[*PMaplet,*PReserved]])(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    if !sourcePNodeOwned(group){return no,false}
    n,known:=sourcePDelimitedLength(group.Inner());if !known{return no,false}
    indices:=&sourceParserOpIndices{length:n}
    var pairs []*sourceParserSubBinding
    for i:=0;i<indices.length;i++{
        if i==0{pairs=append(pairs,&sourceParserSubBinding{POpAppObj.PResS(),POpAppObj.PArg(0)})}else{pairs=append(pairs,&sourceParserSubBinding{POpAppObj.PArgS(i),POpAppObj.PArg(0)})}
    }
    vector,known:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*sourceParserSubBinding](),pairs);if !known{return no,false}
    sig,known:=sourceParserSignatureFromVector(vector);if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
func sourceParserExplicitMapComponent(group *PGrouped[*PDelimited[*PMaplet,*PReserved]],key bool)(PType,bool){
    if !sourcePNodeOwned(group){return nil,false}
    first,known:=sourcePDelimitedHead(group.Inner());if !known||!sourcePNodeOwned(first){return nil,false}
    if key{return first.Key().Typ(),true}
    return first.Value().Typ(),true
}
