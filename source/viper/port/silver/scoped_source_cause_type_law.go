// This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0.
// Existing reviewed closed source type equality, relocated to its Silver owner.
package silver

import "unicode/utf8"

func SourceCauseStringEqual(a,b string)(bool,bool){
    if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
    return a==b,true
}

// Source LocalVar's first-list Type operand uses only this closed
// selected recursive Type law. The general cache Type comparison is
// not a cycle witness. Distinct Domain/ADT/backend map products remain
// unavailable here until their nested cycle/collection law is bound.
type SourceCauseTypePair struct{a,b Type}
func SourceCauseTypeEqual(a,b Type,active map[SourceCauseTypePair]bool)(bool,bool){
    at,ak:=SourceMeasureTypeTag(a)
    bt,bk:=SourceMeasureTypeTag(b)
    if !ak||!bk{return false,false}
    if at!=bt{return false,true}
    // All admitted classes are concrete pointers. This source identity
    // short circuit precedes any recursion; a DAG's repeated subtree
    // is not itself evidence of a cycle.
    if a==b{return true,true}
    key:=SourceCauseTypePair{a,b}
    if active[key]{return false,false}
    active[key]=true
    defer delete(active,key)
    switch x:=a.(type){
    case *BackendType:return sourceBackendTypeEqual(x,b.(*BackendType))
    case *TypeVar:
        return SourceCauseStringEqual(x.Name(),b.(*TypeVar).Name())
    case *DomainType:
        y:=b.(*DomainType)
        if sourceMixedDomainTypes(x,y){return sourceMixedDomainEqual(x,y,func(a,b Type)(bool,bool){return SourceCauseTypeEqual(a,b,active)})}
        if ScopedSourceListDomainTypeMarked(x)||ScopedSourceListDomainTypeMarked(y){
            if !scopedSourceListDomainTypeKnown(x)||!scopedSourceListDomainTypeKnown(y){return false,false}
            xo,yo:=x.sourceListDomainType,y.sourceListDomainType
            same,known:=SourceCauseStringEqual(xo.name,yo.name);if !known||!same{return same,known}
            return sourceDomainTypeMapNEqual(xo.partial,yo.partial,func(a,b Type)(bool,bool){return SourceCauseTypeEqual(a,b,active)})
        }
        if ScopedSourceEmptyDomainTypeMarked(x)||ScopedSourceEmptyDomainTypeMarked(y){return sourceEmptyDomainTypeEqual(x,y)}
        if ScopedSourceVectorDomainTypeMarked(x)||ScopedSourceVectorDomainTypeMarked(y){
            if !scopedSourceVectorDomainTypeKnown(x)||!scopedSourceVectorDomainTypeKnown(y){return false,false}
            xo,yo:=x.sourceVectorDomainType,y.sourceVectorDomainType
            same,known:=SourceCauseStringEqual(xo.name,yo.name);if !known||!same{return same,known}
            return sourceDomainTypeMapNEqual(xo.partial,yo.partial,func(a,b Type)(bool,bool){
                return SourceCauseTypeEqual(a,b,active)
            })
        }
        if !scopedSourceDomainTypeKnown(x)||!scopedSourceDomainTypeKnown(y){return false,false}
        xo,yo:=x.sourceDomainType,y.sourceDomainType
        same,known:=SourceCauseStringEqual(xo.name,yo.name);if !known||!same{return same,known}
        if xo.partial==yo.partial{return true,true}
        p:=xo.partial.pair
        value,found,known:=yo.partial.value.Get(p.key)
        if !known||!found{return false,known}
        // Original Map.equals right lookup value == stored left.
        // Reuse the same pair-active guard for recursive Type fields.
        return SourceCauseTypeEqual(value,p.value,active)
    case *SeqType:
        return SourceCauseTypeEqual(x.ElementType(),b.(*SeqType).ElementType(),active)
    case *SetType:
        return SourceCauseTypeEqual(x.ElementType(),b.(*SetType).ElementType(),active)
    case *MultisetType:
        return SourceCauseTypeEqual(x.ElementType(),b.(*MultisetType).ElementType(),active)
    case *MapType:
        y:=b.(*MapType)
        same,known:=SourceCauseTypeEqual(x.KeyType(),y.KeyType(),active)
        if !same||!known{return same,known}
        return SourceCauseTypeEqual(x.ValueType(),y.ValueType(),active)
    case *IntT,*BoolT,*PermT,*RefT,*InternalTypeObjT,*WandT:
        // Tag admission already requires the sole actual singleton.
        return false,true
    default:return false,false
    }
}
