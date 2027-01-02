// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Expression.scala778/930/950/1062 selected actual Explicit collection
// primary elems source List and original derived lazy type/pairs cells.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceExplicitCollectionOwner struct{
    self Exp
    elems sourcewriterlist.List[Exp]
    typ,keyType,valueType Type
    pairs sourcewriterlist.List[*Maplet]
    check sourcewriterlist.List[*ConsistencyError]
}
func sourceExplicitCollectionInput(elems sourcewriterlist.List[Exp])bool{
    return elems.Known()&&!elems.IsEmpty()&&sourcewriterlist.Forall(elems,func(e Exp)bool{return sourcePureFunctionNodeOwned(e)})
}
func sourceNewExplicitSeqList(elems sourcewriterlist.List[Exp],p Position,i Info,t ErrorTrafo)(*ExplicitSeq,bool){
    if !sourceExplicitCollectionInput(elems){return nil,false}
    x:=NewExplicitSeq(elems.Values(),p,i,t)
    x.sourceExplicitCollection=&sourceExplicitCollectionOwner{self:x,elems:elems}
    _,known:=sourceExplicitCollectionFields(x)
    return x,known
}
func sourceNewExplicitSetList(elems sourcewriterlist.List[Exp],p Position,i Info,t ErrorTrafo)(*ExplicitSet,bool){
    if !sourceExplicitCollectionInput(elems){return nil,false}
    x:=NewExplicitSet(elems.Values(),p,i,t)
    x.sourceExplicitCollection=&sourceExplicitCollectionOwner{self:x,elems:elems}
    _,known:=sourceExplicitCollectionFields(x)
    return x,known
}
func sourceNewExplicitMultisetList(elems sourcewriterlist.List[Exp],p Position,i Info,t ErrorTrafo)(*ExplicitMultiset,bool){
    if !sourceExplicitCollectionInput(elems){return nil,false}
    x:=NewExplicitMultiset(elems.Values(),p,i,t)
    x.sourceExplicitCollection=&sourceExplicitCollectionOwner{self:x,elems:elems}
    _,known:=sourceExplicitCollectionFields(x)
    return x,known
}
func sourceNewExplicitMapList(elems sourcewriterlist.List[Exp],p Position,i Info,t ErrorTrafo)(*ExplicitMap,bool){
    if !sourceExplicitCollectionInput(elems){return nil,false}
    x:=NewExplicitMap(elems.Values(),p,i,t)
    x.sourceExplicitCollection=&sourceExplicitCollectionOwner{self:x,elems:elems}
    _,known:=sourceExplicitCollectionFields(x)
    return x,known
}
func sourceExplicitCollectionFields(x Exp)(*sourceExplicitCollectionOwner,bool){
    if !sourcePureFunctionNodeOwned(x){return nil,false}
    var o *sourceExplicitCollectionOwner
    var raw []Exp
    switch v:=x.(type){
    case *ExplicitSeq:o,raw=v.sourceExplicitCollection,v.elems
    case *ExplicitSet:o,raw=v.sourceExplicitCollection,v.elems
    case *ExplicitMultiset:o,raw=v.sourceExplicitCollection,v.elems
    case *ExplicitMap:o,raw=v.sourceExplicitCollection,v.elems
    default:return nil,false
    }
    if o==nil||o.self!=x||!sourceExplicitCollectionInput(o.elems)||!sourceProgramListMatches(o.elems,raw){return nil,false}
    return o,true
}
func sourceExplicitCollectionType(x Exp,lazy *rt.Lazy[Type])Type{
    o,known:=sourceExplicitCollectionFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit collection typ owner"})}
    value,known:=lazy.GetQualified(func()(Type,bool){
        var typ Type
        switch v:=x.(type){
        case *ExplicitMap:
            var k bool
            typ,k=sourceNewSilverMapType(v.KeyType(),v.ValueType());if !k{return nil,false}
        default:
            elem:=sourcewriterlist.Head(o.elems).Typ()
            if !sourcePureFunctionNodeOwned(elem){return nil,false}
            switch x.(type){
            case *ExplicitSeq:
                var k bool
                typ,k=sourceNewSilverCollectionType("SeqType",elem);if !k{return nil,false}
            case *ExplicitSet:
                var k bool
                typ,k=sourceNewSilverCollectionType("SetType",elem);if !k{return nil,false}
            case *ExplicitMultiset:
                var k bool
                typ,k=sourceNewSilverCollectionType("MultisetType",elem);if !k{return nil,false}
            default:return nil,false
            }
        }
        o.typ=typ
        return typ,true
    },func(v Type)bool{return o.typ==v&&sourcePureFunctionNodeOwned(v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit collection typ"})}
    return value
}
func sourceExplicitMapPairs(x *ExplicitMap)(sourcewriterlist.List[*Maplet],bool){
    var no sourcewriterlist.List[*Maplet]
    o,known:=sourceExplicitCollectionFields(x);if !known{return no,false}
    _,known=x.pairs.GetQualified(func()([]*Maplet,bool){
        // Original actual elems.collect with selected Maplet case,
        // fresh strict List before publication in same lazy.
        o.pairs=sourcewriterlist.Collect(o.elems,func(e Exp)(*Maplet,bool){v,ok:=e.(*Maplet);return v,ok})
        return o.pairs.Values(),true
    },func(v []*Maplet)bool{return sourceProgramListMatches(o.pairs,v)})
    if !known{return no,false}
    return o.pairs,true
}
func sourceExplicitMapComponent(x *ExplicitMap,key bool)Type{
    o,known:=sourceExplicitCollectionFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Map component owner"})}
    cache:=&x.valueType
    if key{cache=&x.keyType}
    value,known:=cache.GetQualified(func()(Type,bool){
        pairs,known:=sourceExplicitMapPairs(x);if !known||pairs.IsEmpty(){return nil,false}
        head:=sourcewriterlist.Head(pairs)
        var typ Type
        if key{typ=head.Key().Typ();o.keyType=typ}else{typ=head.Value().Typ();o.valueType=typ}
        return typ,sourcePureFunctionNodeOwned(typ)
    },func(v Type)bool{
        if key{return o.keyType==v&&sourcePureFunctionNodeOwned(v)}
        return o.valueType==v&&sourcePureFunctionNodeOwned(v)
    })
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Map component"})}
    return value
}
