// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual Scala StrictOptimizedIterableOps.strictOptimizedZip selected
// source List and fitting Vector receiver families.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceDomainSeqActualIterator[A any]struct{
    list *sourcewriterlist.SourceListIterator[A]
    vector *sourcewritervec.SourceFittingVectorIterator[A]
    listFamily,emptyVector bool
}
func sourceOpenDomainSeqIterator[A any](v SourceDomainSeq[A])(*sourceDomainSeqActualIterator[A],bool){
    if !v.known(){return nil,false}
    if v.list.Known(){it,k:=sourcewriterlist.NewSourceListIterator(v.list);if !k{return nil,false};return &sourceDomainSeqActualIterator[A]{list:it,listFamily:true},true}
    if v.vector.Len()==0{return &sourceDomainSeqActualIterator[A]{emptyVector:true},true}
    it,k:=sourcewritervec.NewSourceFittingVectorIterator(v.vector);if !k{return nil,false};return &sourceDomainSeqActualIterator[A]{vector:it},true
}
func(i *sourceDomainSeqActualIterator[A])hasNext()(bool,bool){
    if i==nil{return false,false}
    if i.listFamily{return i.list.HasNext()};if i.emptyVector{return false,true}
    return i.vector.HasNext()
}
func(i *sourceDomainSeqActualIterator[A])next()(A,bool){
    var no A;if i==nil||i.emptyVector{return no,false}
    if i.listFamily{return i.list.Next()};return i.vector.Next()
}
func sourceDomainZipEntries[A,B,C any](left SourceDomainSeq[A],right SourceDomainSeq[B],pair func(A,B)C,add func(C)bool)bool{
    // Original builder already allocated; iterator1 then iterator2,
    // short-circuit hasNext left first, next left then right, fresh
    // actual tuple and append before next demands.
    l,k:=sourceOpenDomainSeqIterator(left);if !k{return false};r,k:=sourceOpenDomainSeqIterator(right);if !k{return false}
    for{
        more,k:=l.hasNext();if !k{return false};if !more{return true}
        more,k=r.hasNext();if !k{return false};if !more{return true}
        a,k:=l.next();if !k{return false};b,k:=r.next();if !k||!add(pair(a,b)){return false}
    }
}
func sourceDomainStrictZip[A,B,C any](left SourceDomainSeq[A],right SourceDomainSeq[B],pair func(A,B)C)(SourceDomainSeq[C],bool){
    var no SourceDomainSeq[C]
    if !left.known()||!right.known()||pair==nil{return no,false}
    if left.list.Known(){
        v,k:=sourcewriterlist.BuildAppendOnlyListBuffer(func(add func(C)bool)bool{return sourceDomainZipEntries(left,right,pair,add)})
        return SourceDomainSeqList(v),k
    }
    b,k:=sourcewritervec.NewSourceFittingVectorBuilder[A,C](left.vector);if !k{return no,false}
    if !sourceDomainZipEntries(left,right,pair,b.AddOne){return no,false}
    v,k:=b.Result();return SourceDomainSeqVector(v),k
}
