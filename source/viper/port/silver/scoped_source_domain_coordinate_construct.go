// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.makeTypeCoordinate / concrete constructors.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceDomainCoordinateWitness struct{
    self *sourceDomainCoordinateWitness
    class,companion func(string)bool
    seqModule func()bool
    collection *sourceCollectionClassWitness
}
func(w *sourceDomainCoordinateWitness)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.companion!=nil&&w.seqModule!=nil&&w.collection!=nil}
type sourceDomainCoordinateOwner struct{
    self TypeCoordinate;base *TypeCoordinateBase
    t Type;generic *GenericInstanceTypeCoordinateBase
    name string;args SourceDomainSeq[TypeCoordinate]
    cc *sourceCollectionClassValue
}
func sourceDomainCoordinateBase(c TypeCoordinate)*TypeCoordinateBase{
    switch x:=c.(type){
    case *AtomicTypeCoordinate:if x!=nil{return &x.TypeCoordinateBase}
    case *CollectionTypeCoordinate:if x!=nil{return &x.TypeCoordinateBase}
    case *MapTypeCoordinate:if x!=nil{return &x.TypeCoordinateBase}
    case *DomainInstanceTypeCoordinate:if x!=nil{return &x.TypeCoordinateBase}
    };return nil
}
func sourceDomainCoordinateKnown(c TypeCoordinate)bool{
    b:=sourceDomainCoordinateBase(c);if b==nil||b.sourceCoordinate==nil{return false};o:=b.sourceCoordinate
    if o.self!=c||o.base!=b||o.t!=b.t||!sourceDomainGroundTypeKnown(b.t){return false}
    switch x:=c.(type){
    case *AtomicTypeCoordinate:return o.generic==nil&&!o.args.known()&&o.cc==nil&&x.bit==o.t
    case *CollectionTypeCoordinate:
        if o.generic!=&x.GenericInstanceTypeCoordinateBase||o.cc==nil||!sourceCollectionClassKnown(o.cc.outer)||o.cc.raw!=x.cc{return false}
    case *MapTypeCoordinate:if o.generic!=&x.GenericInstanceTypeCoordinateBase||o.cc!=nil{return false}
    case *DomainInstanceTypeCoordinate:if o.generic!=&x.GenericInstanceTypeCoordinateBase||o.cc!=nil||x.dt!=o.t{return false}
    default:return false
    }
    return o.generic.gt==o.t&&o.generic.gname==o.name&&o.args.matches(o.generic.args)
}
func(b *TypeCoordinateBase)requireSourceCoordinate(){if b.sourceCoordinate!=nil&&(b.sourceCoordinate.base!=b||!sourceDomainCoordinateKnown(b.sourceCoordinate.self)){panic(SourceAnnotationInfoUnavailable{Stage:"source TypeCoordinate reciprocal owner unavailable"})}}
func(b *TypeCoordinateBase)requireOrdinaryCoordinate(){if b.sourceCoordinate!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source TypeCoordinate native entry held"})}}
func sourceDomainCoordinateNativeGuard(x any){if c,k:=x.(TypeCoordinate);k{if b:=sourceDomainCoordinateBase(c);b!=nil{b.requireOrdinaryCoordinate()}}}
func sourceDomainCoordinateInit(c TypeCoordinate,t Type)(*sourceDomainCoordinateOwner,bool){
    b:=sourceDomainCoordinateBase(c);if b==nil||b.sourceCoordinate!=nil{return nil,false}
    b.t=t
    // Original superclass constructor require(t.isConcrete).
    concrete,k:=sourceSelectedTypeConcrete(t);if !k||!concrete{return nil,false}
    return &sourceDomainCoordinateOwner{self:c,base:b,t:t},true
}
func sourceDomainCoordinateInitGeneric(c TypeCoordinate,b *GenericInstanceTypeCoordinateBase,t GenericType,name string,args SourceDomainSeq[TypeCoordinate])(*sourceDomainCoordinateOwner,bool){
    if !args.known(){return nil,false}
    o,k:=sourceDomainCoordinateInit(c,t);if !k{return nil,false}
    b.gname,b.args,b.gt=name,args.values(),t
    o.generic,o.name,o.args=b,name,args
    return o,true
}
func sourceDomainCoordinateTypeParams(d *DomainType)(SourceDomainSeq[*TypeVar],bool){
    var no SourceDomainSeq[*TypeVar]
    switch{
    case ScopedSourceEmptyDomainTypeMarked(d):if !scopedSourceEmptyDomainTypeKnown(d){return no,false};return SourceDomainSeqList(d.sourceEmptyDomainType.params),true
    case ScopedSourceDomainTypeMarked(d):if !scopedSourceDomainTypeKnown(d){return no,false};return SourceDomainSeqList(d.sourceDomainType.params),true
    case ScopedSourceListDomainTypeMarked(d):if !scopedSourceListDomainTypeKnown(d){return no,false};return SourceDomainSeqList(d.sourceListDomainType.params),true
    case ScopedSourceVectorDomainTypeMarked(d):if !scopedSourceVectorDomainTypeKnown(d){return no,false};return SourceDomainSeqVector(d.sourceVectorDomainType.params),true
    default:return no,false
    }
}
func sourceDomainMakeTypeCoordinate(t Type,w *sourceDomainCoordinateWitness)(TypeCoordinate,bool){
    if !sourceDomainGroundTypeKnown(t)||!w.known(){return nil,false}
    switch x:=t.(type){
    case CollectionType:
        if !w.class("CollectionTypeCoordinate"){return nil,false}
        child,k:=sourceDomainMakeTypeCoordinate(x.ElementType(),w);if !k{return nil,false}
        coord:=&CollectionTypeCoordinate{}
        // Original parent args: CollectionClass.ccName receiver before
        // independent getCC receiver, then Seq(etc), then original ct.
        outer,k:=sourceCollectionClassModule(w.collection);if !k{return nil,false}
        inner,k:=sourceCollectionClassModule(w.collection);if !k{return nil,false}
        cc,k:=sourceCollectionClassGetCC(inner,x);if !k{return nil,false}
        name,k:=sourceCollectionClassName(outer,cc);if !k||!w.seqModule(){return nil,false}
        args:=SourceDomainSeqList(sourcewriterlist.Literal[TypeCoordinate](child))
        o,k:=sourceDomainCoordinateInitGeneric(coord,&coord.GenericInstanceTypeCoordinateBase,x,name,args);if !k{return nil,false}
        actual,k:=sourceCollectionClassModule(w.collection);if !k{return nil,false}
        cc,k=sourceCollectionClassGetCC(actual,x);if !k{return nil,false}
        coord.cc,o.cc=cc.raw,cc;coord.sourceCoordinate=o;return coord,sourceDomainCoordinateKnown(coord)
    case *MapType:
        if !w.class("MapTypeCoordinate"){return nil,false}
        key,k:=sourceDomainMakeTypeCoordinate(x.KeyType(),w);if !k{return nil,false}
        value,k:=sourceDomainMakeTypeCoordinate(x.ValueType(),w);if !k{return nil,false}
        coord:=&MapTypeCoordinate{}
        if !w.seqModule(){return nil,false}
        args:=SourceDomainSeqList(sourcewriterlist.Literal[TypeCoordinate](key,value))
        o,k:=sourceDomainCoordinateInitGeneric(coord,&coord.GenericInstanceTypeCoordinateBase,x,"Map",args);if !k{return nil,false}
        coord.sourceCoordinate=o;return coord,sourceDomainCoordinateKnown(coord)
    case BuiltInType:
        // Original AtomicTypeCoordinate companion receiver then its
        // actual fresh class constructor, independent require.
        if !w.companion("AtomicTypeCoordinate$")||!w.class("AtomicTypeCoordinate"){return nil,false}
        coord:=&AtomicTypeCoordinate{bit:x}
        o,k:=sourceDomainCoordinateInit(coord,x);if !k{return nil,false}
        coord.sourceCoordinate=o;return coord,sourceDomainCoordinateKnown(coord)
    case *DomainType:
        if !w.class("DomainInstanceTypeCoordinate"){return nil,false}
        params,k:=sourceDomainCoordinateTypeParams(x);if !k{return nil,false}
        args,k:=sourceLibrarySeqMap(params,func(tv *TypeVar)(TypeCoordinate,bool){
            m,k:=sourceDomainTypeFullMapView(x);if !k{return nil,false}
            v,k:=m.ApplyQualified(tv);if !k{return nil,false}
            return sourceDomainMakeTypeCoordinate(v,w)
        });if !k{return nil,false}
        coord:=&DomainInstanceTypeCoordinate{dt:x}
        name:=x.DomainName()
        o,k:=sourceDomainCoordinateInitGeneric(coord,&coord.GenericInstanceTypeCoordinateBase,x,name,args);if !k{return nil,false}
        coord.sourceCoordinate=o;return coord,sourceDomainCoordinateKnown(coord)
    default:return nil,false // original TypeVar exception held
    }
}
