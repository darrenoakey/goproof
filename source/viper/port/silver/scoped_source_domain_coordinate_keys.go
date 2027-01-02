// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances AtomicTypeCoordinate and abstract generic
// case-class primary equality/hash, subTCs/typeSubstitution.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist")
func sourceDomainCoordinateSeqEqual(a,b SourceDomainSeq[TypeCoordinate])(bool,bool){
    if !a.known()||!b.known(){return false,false}
    if a.list.Known()&&b.list.Known(){return sourcewriterlist.Equal(a.list,b.list,sourceDomainCoordinateEqual)}
    if a.vector.Known()&&b.vector.Known(){return scopedSourceMethodCallVectorEqual(a.vector,b.vector,sourceDomainCoordinateEqual)}
    // Original immutable Seq canEqual and SeqOps.sameElements
    // conditional knownSize check, then actual mixed iterators.
    ka:=sourceTerminationSeqKnownSize(a)
    if ka!=-1{kb:=sourceTerminationSeqKnownSize(b);if kb!=-1{if ka!=kb{return false,true};if ka==0{return true,true}}}
    left,k:=sourceOpenDomainSeqIterator(a);if !k{return false,false};right,k:=sourceOpenDomainSeqIterator(b);if !k{return false,false}
    for{
        more,k:=left.hasNext();if !k{return false,false};if !more{remaining,k:=right.hasNext();return !remaining,k}
        more,k=right.hasNext();if !k||!more{return false,k}
        x,k:=left.next();if !k{return false,false};y,k:=right.next();if !k{return false,false}
        same,k:=sourceDomainCoordinateEqual(x,y);if !k||!same{return same,k}
    }
}
func sourceDomainCoordinateSeqHash(v SourceDomainSeq[TypeCoordinate])(uint32,bool){
    if !v.known(){return 0,false}
    if v.list.Known(){return sourcewriterlist.Hash(v.list,sourceDomainCoordinateHash)}
    hashes:=make([]uint32,v.vector.Len())
    for i:=0;i<v.vector.Len();i++{h,k:=sourceDomainCoordinateHash(v.vector.At(i));if !k{return 0,false};hashes[i]=h}
    return scalavalue.ScalaStrictSeqValueHash(hashes),true
}
func sourceDomainCoordinateEqual(a,b TypeCoordinate)(bool,bool){
    if !sourceDomainCoordinateKnown(a)||!sourceDomainCoordinateKnown(b){return false,false}
    if a==b{return true,true}
    if x,k:=a.(*AtomicTypeCoordinate);k{
        y,k:=b.(*AtomicTypeCoordinate);if !k{return false,true};return SourceTypeEqual(x.bit,y.bit)
    }
    x:=sourceDomainCoordinateBase(a).sourceCoordinate;y:=sourceDomainCoordinateBase(b).sourceCoordinate
    if x.generic==nil||y.generic==nil{return false,true}
    // Original abstract GenericInstanceTypeCoordinate case class:
    // subclasses inherit same canEqual/primary gname,args, not gt.
    same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
    return sourceDomainCoordinateSeqEqual(x.args,y.args)
}
func sourceDomainCoordinateHash(c TypeCoordinate)(uint32,bool){
    if !sourceDomainCoordinateKnown(c){return 0,false}
    if x,k:=c.(*AtomicTypeCoordinate);k{
        bit,k:=SourceTypeHash(x.bit);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("AtomicTypeCoordinate",bit)
    }
    o:=sourceDomainCoordinateBase(c).sourceCoordinate
    name,k:=scalavalue.ScalaUTF16StringHash(o.name);if !k{return 0,false}
    args,k:=sourceDomainCoordinateSeqHash(o.args);if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("GenericInstanceTypeCoordinate",name,args)
}
func sourceDomainCoordinateOps()(*scalachamp.Ops[TypeCoordinate],bool){
    return scalachamp.NewOps(sourceDomainCoordinateHash,sourceDomainCoordinateEqual,func(a,b TypeCoordinate)(bool,bool){return a==b,sourceDomainCoordinateKnown(a)&&sourceDomainCoordinateKnown(b)})
}
func sourceDomainCoordinateSubTCs(c TypeCoordinate,ops *scalachamp.Ops[TypeCoordinate])(scalachamp.Set[TypeCoordinate],bool){
    var no scalachamp.Set[TypeCoordinate]
    if !sourceDomainCoordinateKnown(c){return no,false}
    o:=sourceDomainCoordinateBase(c).sourceCoordinate
    if o.generic==nil{return scalachamp.Empty(ops,scalachamp.SetFactory)}
    // Original retained args.toSet: factory knownSize0 fast path,
    // positive fresh builder before actual sequence iterator.
    if sourceTerminationSeqKnownSize(o.args)==0{return scalachamp.Empty(ops,scalachamp.SetFactory)}
    b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return no,false}
    it,k:=sourceOpenDomainSeqIterator(o.args);if !k{return no,false}
    for{more,k:=it.hasNext();if !k{return no,false};if !more{break};v,k:=it.next();if !k||!b.Add(v){return no,false}}
    return b.Result(),true
}
func sourceDomainCoordinateTypeSubstitution(c GenericInstanceTypeCoordinate)(sourceTypeSubstitution,bool){
    var no sourceTypeSubstitution
    if !sourceDomainCoordinateKnown(c){return no,false}
    switch x:=c.(type){
    case *CollectionTypeCoordinate,*MapTypeCoordinate:return sourceTypeSubstitution{map0:ScopedSourceDomainEmptyTypeMap()},true
    case *DomainInstanceTypeCoordinate:
        d:=x.dt
        switch{
        case ScopedSourceEmptyDomainTypeMarked(d):if !scopedSourceEmptyDomainTypeKnown(d){return no,false};return sourceTypeSubstitution{map0:d.sourceEmptyDomainType.full},true
        case ScopedSourceDomainTypeMarked(d):if !scopedSourceDomainTypeKnown(d){return no,false};return sourceTypeSubstitution{map1:ScopedSourceDomainTypeMap1{owner:d.sourceDomainType.full}},true
        case ScopedSourceListDomainTypeMarked(d):if !scopedSourceListDomainTypeKnown(d){return no,false};return sourceTypeSubstitution{mapN:d.sourceListDomainType.full},true
        case ScopedSourceVectorDomainTypeMarked(d):if !scopedSourceVectorDomainTypeKnown(d){return no,false};return sourceTypeSubstitution{mapN:d.sourceVectorDomainType.full},true
        }
    }
    return no,false
}
