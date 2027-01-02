// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned Silver Type.scala56–205 and AdtASTExtension.scala111–112.
// Closed actual source Silver Type first-list product law for Gobra
// TerminationDomainTransformer.scala50–56 distinct prerequisite; shared
// without semantic changes for other actual source Silver product owners.
// Not general Silver Node equality or ExtensionType fallback.
package silver

import (
    "unicode/utf8"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/rt"
)

type SourceMeasureTypeFields struct{
    Tag string
    Name string
    Children []Type
    TypeBindings rt.Map[*TypeVar,Type]
    StringBindings rt.Map[string,string]
}

// Class and actual singleton admission precede any product access.
// In particular, source self/class equality does not demand a Map
// binding projection or recursively evaluate a child.
func SourceMeasureTypeTag(t Type)(string,bool){
    if sourceSiliconEmbeddingKnown(t){return "ViperEmbedding",true}
    switch x:=t.(type){
    case *IntT:return "Int",x==Int
    case *BoolT:return "Bool",x==Bool
    case *PermT:return "Perm",x==Perm
    case *RefT:return "Ref",x==Ref
    case *InternalTypeObjT:return "InternalType",x==InternalTypeObj
    case *WandT:return "Wand",x==Wand
    case *SeqType:return "SeqType",x!=nil&&(!sourceSilverCollectionMarked(x)||sourceSilverCollectionKnown(x))
    case *SetType:return "SetType",x!=nil&&(!sourceSilverCollectionMarked(x)||sourceSilverCollectionKnown(x))
    case *MultisetType:return "MultisetType",x!=nil&&(!sourceSilverCollectionMarked(x)||sourceSilverCollectionKnown(x))
    case *MapType:return "MapType",x!=nil&&(!sourceSilverCollectionMarked(x)||sourceSilverCollectionKnown(x))
    case *TypeVar:return "TypeVar",x!=nil
    case *DomainType:return "DomainType",x!=nil&&(!ScopedSourceDomainTypeMarked(x)||scopedSourceDomainTypeKnown(x))&&(!ScopedSourceVectorDomainTypeMarked(x)||scopedSourceVectorDomainTypeKnown(x))&&(!ScopedSourceEmptyDomainTypeMarked(x)||scopedSourceEmptyDomainTypeKnown(x))&&(!ScopedSourceListDomainTypeMarked(x)||scopedSourceListDomainTypeKnown(x))
    case *AdtType:return "AdtType",x!=nil
    case *BackendType:return "BackendType",x!=nil&&(!sourceBackendTypeMarked(x)||sourceBackendTypeKnown(x))
    default:return "",false
    }
}

// Real first-list getters, not reflection or derived attributes.
// Case objects admit only the actual singleton. Domain/ADT second-list
// typeParameters and derived full typVarsMap are NOT product fields.
func SourceMeasureTypeFieldsOf(t Type)(SourceMeasureTypeFields,bool){
    if sourceSilverCollectionMarked(t)&&!sourceSilverCollectionKnown(t){return SourceMeasureTypeFields{},false}
    switch x:=t.(type){
    case *IntT:return SourceMeasureTypeFields{Tag:"Int"},x==Int
    case *BoolT:return SourceMeasureTypeFields{Tag:"Bool"},x==Bool
    case *PermT:return SourceMeasureTypeFields{Tag:"Perm"},x==Perm
    case *RefT:return SourceMeasureTypeFields{Tag:"Ref"},x==Ref
    case *InternalTypeObjT:return SourceMeasureTypeFields{Tag:"InternalType"},x==InternalTypeObj
    case *WandT:return SourceMeasureTypeFields{Tag:"Wand"},x==Wand
    case *SeqType:
        if x!=nil{return SourceMeasureTypeFields{Tag:"SeqType",Children:[]Type{x.ElementType()}},true}
    case *SetType:
        if x!=nil{return SourceMeasureTypeFields{Tag:"SetType",Children:[]Type{x.ElementType()}},true}
    case *MultisetType:
        if x!=nil{return SourceMeasureTypeFields{Tag:"MultisetType",Children:[]Type{x.ElementType()}},true}
    case *MapType:
        if x!=nil{return SourceMeasureTypeFields{Tag:"MapType",Children:[]Type{x.KeyType(),x.ValueType()}},true}
    case *TypeVar:
        if x!=nil{return SourceMeasureTypeFields{Tag:"TypeVar",Name:x.Name()},true}
    case *DomainType:
        if x!=nil&&(!ScopedSourceDomainTypeMarked(x)||scopedSourceDomainTypeKnown(x))&&(!ScopedSourceVectorDomainTypeMarked(x)||scopedSourceVectorDomainTypeKnown(x))&&(!ScopedSourceEmptyDomainTypeMarked(x)||scopedSourceEmptyDomainTypeKnown(x))&&(!ScopedSourceListDomainTypeMarked(x)||scopedSourceListDomainTypeKnown(x)){return SourceMeasureTypeFields{Tag:"DomainType",Name:x.DomainName(),TypeBindings:x.PartialTypVarsMap()},true}
    case *AdtType:
        if x!=nil{return SourceMeasureTypeFields{Tag:"AdtType",Name:x.AdtName(),TypeBindings:x.PartialTypVarsMap()},true}
    case *BackendType:
        if x!=nil&&(!sourceBackendTypeMarked(x)||sourceBackendTypeKnown(x)){return SourceMeasureTypeFields{Tag:"BackendType",Name:x.ViperName(),StringBindings:x.Interpretations()},true}
    }
    return SourceMeasureTypeFields{},false
}

// The native Map projection preserves these actual bindings, not Scala
// iterator order after promotion. For the closed pure TypeVar(name)
// key law summarize uniqueness by validated name; never iterate this
// auxiliary index as a source Map or guess hash order. Equality/hash
// of immutable source Maps are order-independent on pure values.
func sourceMeasureTypeBindingIndex(xs []rt.Tuple2[*TypeVar,Type])(map[string]Type,bool){
    keys:=make(map[string]Type,len(xs))
    for _,kv:=range xs{
        if kv.F1==nil||!utf8.ValidString(kv.F1.Name()){return nil,false}
        Name:=kv.F1.Name()
        if _,exists:=keys[name];exists{return nil,false}
        keys[name]=kv.F2
    }
    return keys,true
}
func sourceMeasureStringBindingIndex(xs []rt.Tuple2[string,string])(map[string]string,bool){
    keys:=make(map[string]string,len(xs))
    for _,kv:=range xs{
        if !utf8.ValidString(kv.F1)||!utf8.ValidString(kv.F2){return nil,false}
        if _,exists:=keys[kv.F1];exists{return nil,false}
        keys[kv.F1]=kv.F2
    }
    return keys,true
}

func SourceTypeEqual(a,b Type)(bool,bool){
    xt,xKnown:=SourceMeasureTypeTag(a)
    yt,yKnown:=SourceMeasureTypeTag(b)
    if !xKnown||!yKnown{return false,false}
    if xt!=yt{return false,true}
    if xt=="ViperEmbedding"{return a.(sourceSiliconEmbeddingType).SourceViperEmbeddingEqual(b)}
    if xt=="BackendType"{x,y:=a.(*BackendType),b.(*BackendType);if sourceBackendTypeMarked(x)||sourceBackendTypeMarked(y){return sourceBackendTypeEqual(x,y)}}
    if xt=="DomainType"{
        a,b:=a.(*DomainType),b.(*DomainType)
        if sourceMixedDomainTypes(a,b){return sourceMixedDomainEqual(a,b,SourceTypeEqual)}
        if ScopedSourceListDomainTypeMarked(a)||ScopedSourceListDomainTypeMarked(b){return sourceListDomainTypeEqual(a,b)}
        if ScopedSourceEmptyDomainTypeMarked(a)||ScopedSourceEmptyDomainTypeMarked(b){return sourceEmptyDomainTypeEqual(a,b)}
        if ScopedSourceVectorDomainTypeMarked(a)||ScopedSourceVectorDomainTypeMarked(b){return sourceVectorDomainTypeEqual(a,b)}
        if ScopedSourceDomainTypeMarked(a)||ScopedSourceDomainTypeMarked(b){return sourceDomainTypeEqual(a,b)}
    }
    // Every admitted concrete Type is a pointer; source constructor
    // produced pointer identity equals itself. No equality of a
    // noncomparable arbitrary interface value is attempted.
    if a==b{return true,true}
    x,_:=SourceMeasureTypeFieldsOf(a)
    y,_:=SourceMeasureTypeFieldsOf(b)
    switch x.Tag{
    case "Int","Bool","Perm","Ref","InternalType","Wand":
        return false,true // only the actual singleton can be admitted
    case "SeqType","SetType","MultisetType","MapType":
        for i,t:=range x.Children{
            equal,known:=SourceTypeEqual(t,y.Children[i])
            if !equal||!known{return equal,known}
        }
        return true,true
    case "TypeVar","DomainType","AdtType","BackendType":
        if !utf8.ValidString(x.Name)||!utf8.ValidString(y.Name){return false,false}
        if x.Name!=y.Name{return false,true}
        switch x.Tag{
        case "TypeVar":return true,true
        case "DomainType","AdtType":
            if x.TypeBindings.Len()!=y.TypeBindings.Len(){return false,true}
            left:=x.TypeBindings.Entries()
            if _,known:=sourceMeasureTypeBindingIndex(left);!known{return false,false}
            right,known:=sourceMeasureTypeBindingIndex(y.TypeBindings.Entries())
            if !known{return false,false}
            for _,kv:=range left{
                value,found:=right[kv.F1.Name()]
                if !found{return false,true}
                // Actual collection.Map.equals right.get(key)==left.
                equal,known:=SourceTypeEqual(value,kv.F2)
                if !equal||!known{return equal,known}
            }
            return true,true
        case "BackendType":
            if x.StringBindings.Len()!=y.StringBindings.Len(){return false,true}
            left:=x.StringBindings.Entries()
            if _,known:=sourceMeasureStringBindingIndex(left);!known{return false,false}
            right,known:=sourceMeasureStringBindingIndex(y.StringBindings.Entries())
            if !known{return false,false}
            for _,kv:=range left{
                value,found:=right[kv.F1]
                if !found||value!=kv.F2{return false,true}
            }
            return true,true
        }
    }
    return false,false
}

func sourceMeasureTypeBindingsHash(xs []rt.Tuple2[*TypeVar,Type])(uint32,bool){
    if _,known:=sourceMeasureTypeBindingIndex(xs);!known{return 0,false}
    hashes:=make([]uint32,0,len(xs))
    for _,kv:=range xs{
        k,known:=SourceTypeHash(kv.F1);if !known{return 0,false}
        v,known:=SourceTypeHash(kv.F2);if !known{return 0,false}
        h,known:=scalavalue.ScalaCaseClassValueHash("Tuple2",k,v);if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return scalavalue.ScalaMapValueHash(hashes),true
}
func sourceMeasureStringBindingsHash(xs []rt.Tuple2[string,string])(uint32,bool){
    if _,known:=sourceMeasureStringBindingIndex(xs);!known{return 0,false}
    hashes:=make([]uint32,0,len(xs))
    for _,kv:=range xs{
        k,known:=scalavalue.ScalaUTF16StringHash(kv.F1);if !known{return 0,false}
        v,known:=scalavalue.ScalaUTF16StringHash(kv.F2);if !known{return 0,false}
        h,known:=scalavalue.ScalaCaseClassValueHash("Tuple2",k,v);if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return scalavalue.ScalaMapValueHash(hashes),true
}

// Actual source generated hashCode uses product prefix and original
// first-list fields. Hashable.entityHash is a different lazy value, not
// hashCode. The six zero-field case objects hash their class prefix.
// Closed supported original constructors are immutable acyclic types;
// arbitrary extension or unsupported native key projection is technical.
func SourceTypeHash(a Type)(uint32,bool){
    if sourceSiliconEmbeddingKnown(a){return a.(sourceSiliconEmbeddingType).SourceViperEmbeddingHash()}
    if x,ok:=a.(*BackendType);ok&&sourceBackendTypeMarked(x){return sourceBackendTypeHash(x)}
    if d,ok:=a.(*DomainType);ok&&ScopedSourceListDomainTypeMarked(d){return sourceListDomainTypeHash(d)}
    if d,ok:=a.(*DomainType);ok&&ScopedSourceEmptyDomainTypeMarked(d){return sourceEmptyDomainTypeHash(d)}
    if d,ok:=a.(*DomainType);ok&&ScopedSourceVectorDomainTypeMarked(d){return sourceVectorDomainTypeHash(d)}
    if d,ok:=a.(*DomainType);ok&&ScopedSourceDomainTypeMarked(d){return sourceDomainTypeHash(d)}
    x,known:=SourceMeasureTypeFieldsOf(a)
    if !known{return 0,false}
    switch x.Tag{
    case "Int","Bool","Perm","Ref","InternalType","Wand":return scalavalue.ScalaUTF16StringHash(x.Tag)
    case "SeqType","SetType","MultisetType","MapType":
        fields:=make([]uint32,0,len(x.Children))
        for _,child:=range x.Children{
            h,known:=SourceTypeHash(child);if !known{return 0,false}
            fields=append(fields,h)
        }
        return scalavalue.ScalaCaseClassValueHash(x.Tag,fields...)
    case "TypeVar","DomainType","AdtType","BackendType":
        name,known:=scalavalue.ScalaUTF16StringHash(x.Name)
        if !known{return 0,false}
        switch x.Tag{
        case "TypeVar":return scalavalue.ScalaCaseClassValueHash(x.Tag,name)
        case "DomainType","AdtType":
            h,known:=sourceMeasureTypeBindingsHash(x.TypeBindings.Entries())
            if !known{return 0,false}
            return scalavalue.ScalaCaseClassValueHash(x.Tag,name,h)
        case "BackendType":
            h,known:=sourceMeasureStringBindingsHash(x.StringBindings.Entries())
            if !known{return 0,false}
            return scalavalue.ScalaCaseClassValueHash(x.Tag,name,h)
        }
    }
    return 0,false
}

// Actual retained source reference identity in the same closed Type domain.
// The class/singleton admission precedes the Go pointer comparison.
func SourceTypeSame(a,b Type)(bool,bool){
    if _,known:=SourceMeasureTypeTag(a);!known{return false,false}
    if _,known:=SourceMeasureTypeTag(b);!known{return false,false}
    return a==b,true
}
