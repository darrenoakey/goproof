// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala517–552 actual collection type eager independent
// typeArguments and subNodes Lists, original concrete grouped fields.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceParserCollectionOwner struct{
    self PGenericType
    keyword *PReserved
    group PNode
    pair *PPairArgument[PType,PType]
    args,nodes sourcewriterlist.List[PType]
}
func sourceNewPSeqType(k *PReserved,g *PGrouped[PType],pos Pos)*PSeqType{
    x:=NewPSeqType(k,g,pos);x.sourceCollection=sourceBindParserSingleCollection(x,k,g);return x
}
func sourceNewPSetType(k *PReserved,g *PGrouped[PType],pos Pos)*PSetType{
    x:=NewPSetType(k,g,pos);x.sourceCollection=sourceBindParserSingleCollection(x,k,g);return x
}
func sourceNewPMultisetType(k *PReserved,g *PGrouped[PType],pos Pos)*PMultisetType{
    x:=NewPMultisetType(k,g,pos);x.sourceCollection=sourceBindParserSingleCollection(x,k,g);return x
}
func sourceBindParserSingleCollection(x PGenericType,k *PReserved,g *PGrouped[PType])*sourceParserCollectionOwner{
    if !sourcePNodeOwned(x)||!sourcePNodeOwned(k)||!sourcePNodeOwned(g){panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection type constructor"})}
    // Actual typeArguments then independently subNodes, each Seq.
    a:=g.Inner()
    if !sourcePNodeOwned(a){panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection type argument"})}
    args:=sourcewriterlist.Literal(a)
    n:=g.Inner()
    nodes:=sourcewriterlist.Literal(n)
    return &sourceParserCollectionOwner{self:x,keyword:k,group:g,args:args,nodes:nodes}
}
func sourceNewPMapType(k *PReserved,g *PGrouped[*PPairArgument[PType,PType]],pos Pos)*PMapType{
    x:=NewPMapType(k,g,pos)
    if !sourcePNodeOwned(x)||!sourcePNodeOwned(k)||!sourcePNodeOwned(g)||!sourcePNodeOwned(g.Inner()){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Map type constructor"})}
    // Original Map subNodes before independent typeArguments.
    first:=x.KeyType();second:=x.ValueType()
    if !sourcePNodeOwned(first)||!sourcePNodeOwned(second){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Map type arguments"})}
    nodes:=sourcewriterlist.Literal(first,second)
    args:=sourcewriterlist.Literal(x.KeyType(),x.ValueType())
    x.sourceCollection=&sourceParserCollectionOwner{self:x,keyword:k,group:g,pair:g.Inner(),args:args,nodes:nodes}
    return x
}
func sourceParserCollectionFields(x PGenericType)(*sourceParserCollectionOwner,bool){
    if !sourcePNodeOwned(x){return nil,false}
    var o *sourceParserCollectionOwner
    var key *PReserved
    var group PNode
    var pair *PPairArgument[PType,PType]
    var values []PType
    switch v:=x.(type){
    case *PSeqType:o,key,group=v.sourceCollection,v.seq,v.elementType;if !sourcePNodeOwned(v.elementType){return nil,false};values=[]PType{v.elementType.Inner()}
    case *PSetType:o,key,group=v.sourceCollection,v.set,v.elementType;if !sourcePNodeOwned(v.elementType){return nil,false};values=[]PType{v.elementType.Inner()}
    case *PMultisetType:o,key,group=v.sourceCollection,v.multiset,v.elementType;if !sourcePNodeOwned(v.elementType){return nil,false};values=[]PType{v.elementType.Inner()}
    case *PMapType:o,key,group=v.sourceCollection,v.map_,v.typ;if !sourcePNodeOwned(v.typ)||!sourcePNodeOwned(v.typ.Inner()){return nil,false};pair=v.typ.Inner();values=[]PType{pair.First(),pair.Second()}
    default:return nil,false
    }
    if o==nil||o.self!=x||o.keyword!=key||!sourcePNodeOwned(key)||o.group!=group||o.pair!=pair{return nil,false}
    if !sourceProgramListMatches(o.args,values)||!sourceProgramListMatches(o.nodes,values){return nil,false}
    for _,value:=range values{if !sourcePNodeOwned(value){return nil,false}}
    return o,true
}
