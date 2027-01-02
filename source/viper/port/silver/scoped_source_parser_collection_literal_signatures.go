// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1246–1292/1358–1410 selected literal type/signature
// getters. Dynamic empty element type and explicit Option are independent.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourceParserLiteralCollectionType(kind string,p PType)(PType,bool){
    if !sourcePNodeOwned(p){return nil,false}
    if _,unknown:=p.(*PUnknown);unknown{return NewPUnknown(),true}
    return sourceParserMakeCollectionType(kind,p)
}
func sourceParserEmptyLiteralElement(annot sourceoption.Option[*PGrouped[PType]])(PType,bool){
    if !annot.Known(){return nil,false}
    // Actual pAnnotatedType.map(_.inner) fresh Some or None,
    // then by-name getOrElse fresh TypeVar only on absent.
    mapped:=sourceoption.None[PType]()
    if annot.IsDefined(){g:=annot.Get();if !sourcePNodeOwned(g){return nil,false};mapped=sourceoption.Some(g.Inner())}
    if mapped.IsDefined(){return mapped.Get(),true}
    return sourceParserTypeVar("#E"),true
}
func sourceParserEmptyLiteralExplicit(annot sourceoption.Option[*PGrouped[PType]])(sourceoption.Option[PType],bool){
    no:=sourceoption.None[PType]()
    t,known:=sourceParserEmptyLiteralElement(annot);if !known{return no,false}
    name,known:=sourceParserTypeVarMatch(t);if !known{return no,false}
    if name.IsDefined()&&name.Get()=="#E"{return no,true}
    return sourceoption.Some(t),true
}
func sourceParserEmptyLiteralSignatures(kind string,annot sourceoption.Option[*PGrouped[PType]])(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    key:=POpAppObj.PResS()
    elem,known:=sourceParserEmptyLiteralElement(annot);if !known{return no,false}
    value,known:=sourceParserLiteralCollectionType(kind,elem);if !known{return no,false}
    sig,known:=sourceParserSigMap(&sourceParserSubBinding{key,value});if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
func sourceParserExplicitLiteralSignatures(kind string,args sourcewriterlist.List[PExp])(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    if !args.Known()||args.IsEmpty(){return no,false}
    // Original (0 until args.size).map strict indexed Vector,
    // each callback fresh independent PArg(0) and arrow tuple.
    indices:=&sourceParserOpIndices{length:args.Len()}
    var pairs []*sourceParserSubBinding
    for n:=0;n<indices.length;n++{
        if n==0{
            key:=POpAppObj.PResS()
            value,known:=sourceParserLiteralCollectionType(kind,POpAppObj.PArg(0));if !known{return no,false}
            pairs=append(pairs,&sourceParserSubBinding{key,value})
        }else{pairs=append(pairs,&sourceParserSubBinding{POpAppObj.PArgS(n),POpAppObj.PArg(0)})}
    }
    vector,known:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*sourceParserSubBinding](),pairs);if !known{return no,false}
    sig,known:=sourceParserSignatureFromVector(vector);if !known{return no,false}
    return sourcewriterlist.Literal(sig),true
}
