// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.scala377–384 down1Types.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceDomainGroundTypeKnown(t Type)bool{
    if !sourcePureFunctionNodeOwned(t){return false}
    switch x:=t.(type){
    case *DomainType:
        switch{case ScopedSourceEmptyDomainTypeMarked(x):return scopedSourceEmptyDomainTypeKnown(x);case ScopedSourceDomainTypeMarked(x):return scopedSourceDomainTypeKnown(x);case ScopedSourceVectorDomainTypeMarked(x):return scopedSourceVectorDomainTypeKnown(x);case ScopedSourceListDomainTypeMarked(x):return scopedSourceListDomainTypeKnown(x)}
        return false
    case CollectionType,*MapType:return sourceSilverCollectionKnown(t)
    case *TypeVar:return sourceDomainTypeKeyKnown(x)
    case BuiltInType:_,k:=SourceMeasureTypeTag(t);return k
    default:return false
    }
}
// Technical source law is canonical across the selected source
// collectGroundTypes and groundTypeInstances. This is not an original
// Set/Map allocation or callback occurrence; it only ensures identical
// retained source key law without comparing arbitrary function pointers.
var sourceDomainGroundTypeLaw=func()*scalachamp.Ops[Type]{
    ops,k:=scalachamp.NewOps(func(t Type)(uint32,bool){if !sourceDomainGroundTypeKnown(t){return 0,false};return SourceTypeHash(t)},func(a,b Type)(bool,bool){if !sourceDomainGroundTypeKnown(a)||!sourceDomainGroundTypeKnown(b){return false,false};return SourceTypeEqual(a,b)},func(a,b Type)(bool,bool){return a==b,sourceDomainGroundTypeKnown(a)&&sourceDomainGroundTypeKnown(b)})
    if !k{return nil};return ops
}()
func sourceDomainGroundTypeOps()(*scalachamp.Ops[Type],bool){return sourceDomainGroundTypeLaw,sourceDomainGroundTypeLaw!=nil}
func sourceDomainTypeFullMapView(d *DomainType)(scalachamp.Map[*TypeVar,Type],bool){
    var no scalachamp.Map[*TypeVar,Type]
    switch{
    case ScopedSourceDomainTypeMarked(d):if !scopedSourceDomainTypeKnown(d){return no,false};return d.sourceDomainType.full.value,true
    case ScopedSourceVectorDomainTypeMarked(d):if !scopedSourceVectorDomainTypeKnown(d){return no,false};return d.sourceVectorDomainType.full.owner.source,true
    case ScopedSourceListDomainTypeMarked(d):if !scopedSourceListDomainTypeKnown(d){return no,false};return d.sourceListDomainType.full.owner.source,true
    case ScopedSourceEmptyDomainTypeMarked(d):if !scopedSourceEmptyDomainTypeKnown(d){return no,false};return scalachamp.EmptyMap(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory)
    default:return no,false
    }
}
func sourceDomainDown1Types(t Type,ops *scalachamp.Ops[Type])(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if !sourceDomainGroundTypeKnown(t)||ops==nil{return no,false}
    switch x:=t.(type){
    case *DomainType:
        m,k:=sourceDomainTypeFullMapView(x);if !k{return no,false}
        // Actual typVarsMap.values fresh iterable with knownSize from
        // map, Set.from zero fast path, otherwise builder then
        // independent original map values iterator (no fresh bindings).
        if m.Len()==0{return scalachamp.Empty(ops,scalachamp.SetFactory)}
        b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return no,false}
        it,k:=scalachamp.NewSourceMapValueIterator(m);if !k{return no,false}
        for{more,k:=it.HasNext();if !k{return no,false};if !more{break};v,k:=it.Next();if !k||!b.Add(v){return no,false}}
        return b.Result(),true
    case CollectionType:
        e:=x.ElementType()
        b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!b.Add(e){return no,false};return b.Result(),true
    case *MapType:
        key,value:=x.KeyType(),x.ValueType()
        b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!b.Add(key)||!b.Add(value){return no,false};return b.Result(),true
    case BuiltInType,*TypeVar:return scalachamp.Empty(ops,scalachamp.SetFactory)
    default:return no,false
    }
}
