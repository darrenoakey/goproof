// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Type.scala85–143 actual CollectionType eager TypeVar, List and Map
// derived fields and MapType independent K/E values.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceSilverCollectionTypeOwner struct{
    self GenericType
    params sourcewriterlist.List[*TypeVar]
    mapping ScopedSourceDomainTypeMapN
    first,second Type
    firstParam,secondParam *TypeVar
}
func sourceSilverCollectionMapLiteral(first,second *ScopedSourceTypeBinding)(ScopedSourceDomainTypeMapN,bool){
    var no ScopedSourceDomainTypeMapN
    // Actual selected Map literal varargs tuple values already
    // evaluated before Map.apply builds its compact map.
    if !first.known()||second!=nil&&!second.known(){return no,false}
    b,k:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return no,false}
    if !b.Add(first.key,first.value){return no,false}
    if second!=nil&&!b.Add(second.key,second.value){return no,false}
    return sourceDomainTypeMapNResult(b.Result())
}
func sourceNewSilverCollectionType(kind string,elem Type)(CollectionType,bool){
    if !sourcePureFunctionNodeOwned(elem){return nil,false}
    var x CollectionType
    var base *CollectionTypeBase
    switch kind{
    case "SeqType":
        v:=&SeqType{elementType:elem};v.InitSelf(v);x,base=v,&v.CollectionTypeBase
    case "SetType":
        v:=&SetType{elementType:elem};v.InitSelf(v);x,base=v,&v.CollectionTypeBase
    case "MultisetType":
        v:=&MultisetType{elementType:elem};v.InitSelf(v);x,base=v,&v.CollectionTypeBase
    default:return nil,false
    }
    // Original CollectionType trait vals in order.
    param:=NewTypeVar("X")
    params:=sourcewriterlist.Literal(param)
    pair:=NewScopedSourceTypeBinding(param,elem)
    m,k:=sourceSilverCollectionMapLiteral(pair,nil);if !k{return nil,false}
    base.typeParameter=param;base.typeParameters=params.Values();base.typVarsMap=m.owner.native
    base.sourceCollectionType=&sourceSilverCollectionTypeOwner{self:x,params:params,mapping:m,first:elem,firstParam:param}
    _,k=sourceSilverCollectionFields(x)
    return x,k
}
func sourceNewSilverMapType(key,value Type)(*MapType,bool){
    if !sourcePureFunctionNodeOwned(key)||!sourcePureFunctionNodeOwned(value){return nil,false}
    x:=&MapType{keyType:key,valueType:value};x.InitSelf(x)
    // Original independent K then E constructors, source List, then
    // both literal tuple arguments before Map.apply.
    kParam,eParam:=NewTypeVar("K"),NewTypeVar("E")
    params:=sourcewriterlist.Literal(kParam,eParam)
    first,second:=NewScopedSourceTypeBinding(kParam,key),NewScopedSourceTypeBinding(eParam,value)
    m,k:=sourceSilverCollectionMapLiteral(first,second);if !k{return nil,false}
    x.keyTypeParameter=kParam;x.valueTypeParameter=eParam;x.typeParameters=params.Values();x.typVarsMap=m.owner.native
    x.sourceCollectionType=&sourceSilverCollectionTypeOwner{self:x,params:params,mapping:m,first:key,second:value,firstParam:kParam,secondParam:eParam}
    _,k=sourceSilverCollectionFields(x)
    return x,k
}
func sourceSilverCollectionMarked(t Type)bool{
    switch v:=t.(type){
    case *SeqType:return v!=nil&&v.sourceCollectionType!=nil
    case *SetType:return v!=nil&&v.sourceCollectionType!=nil
    case *MultisetType:return v!=nil&&v.sourceCollectionType!=nil
    case *MapType:return v!=nil&&v.sourceCollectionType!=nil
    }
    return false
}
func sourceSilverCollectionFields(t Type)(*sourceSilverCollectionTypeOwner,bool){
    if !sourceSilverCollectionMarked(t)||!sourcePureFunctionNodeOwned(t){return nil,false}
    var o *sourceSilverCollectionTypeOwner
    var params []*TypeVar
    var first,second Type
    var fp,sp *TypeVar
    var native rt.Map[*TypeVar,Type]
    switch v:=t.(type){
    case CollectionType:
        switch x:=v.(type){
        case *SeqType:o=x.sourceCollectionType
        case *SetType:o=x.sourceCollectionType
        case *MultisetType:o=x.sourceCollectionType
        default:return nil,false
        }
        first,fp,params,native=v.ElementType(),v.TypeParameter(),v.TypeParameters(),v.TypVarsMap()
    case *MapType:o=v.sourceCollectionType;first,second,fp,sp,params,native=v.keyType,v.valueType,v.keyTypeParameter,v.valueTypeParameter,v.typeParameters,v.typVarsMap
    default:return nil,false
    }
    if o==nil||o.self!=t||!o.mapping.known()||o.mapping.owner.native!=native||o.first!=first||o.second!=second||o.firstParam!=fp||o.secondParam!=sp||!sourceProgramListMatches(o.params,params)||!sourcePureFunctionNodeOwned(first)||!sourceDomainTypeKeyKnown(fp){return nil,false}
    if sp==nil{
        if second!=nil||fp.Name()!="X"||o.params.Len()!=1||o.mapping.owner.source.Len()!=1{return nil,false}
    }else{
        if !sourcePureFunctionNodeOwned(second)||!sourceDomainTypeKeyKnown(sp)||fp.Name()!="K"||sp.Name()!="E"||o.params.Len()!=2||o.mapping.owner.source.Len()!=2{return nil,false}
    }
    return o,true
}
func sourceSilverCollectionKnown(t Type)bool{_,k:=sourceSilverCollectionFields(t);return k}
