// Scala2.13.18 StrictOptimizedSeqOps.distinctBy selected concrete
// List and fitting Vector actual source builder/iterator chronology.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceDomainInstanceDistinct[A any](src SourceDomainSeq[A],ops *scalachamp.Ops[A])(SourceDomainSeq[A],bool){
    var no SourceDomainSeq[A]
    if !src.known()||ops==nil{return no,false}
    // Original newSpecificBuilder before fresh mutable.HashSet.empty,
    // then actual source iterator and each seen.add before addOne.
    if src.list.Known(){
        result,k:=sourcewriterlist.BuildAppendOnlyListBuffer(func(add func(A)bool)bool{
            seen,k:=scalachamp.NewSourceDistinctSet(ops);if !k{return false}
            it,k:=sourcewriterlist.NewSourceListIterator(src.list);if !k{return false}
            for{more,k:=it.HasNext();if !k{return false};if !more{return true};v,k:=it.Next();if !k{return false};fresh,k:=seen.Add(v);if !k||fresh&&!add(v){return false}}
        });return SourceDomainSeqList(result),k
    }
    builder,k:=sourcewritervec.NewSourceFittingVectorBuilder[A,A](src.vector);if !k{return no,false}
    seen,k:=scalachamp.NewSourceDistinctSet(ops);if !k{return no,false}
    if src.vector.Len()==0{v,k:=builder.Result();return SourceDomainSeqVector(v),k}
    it,k:=sourcewritervec.NewSourceFittingVectorIterator(src.vector);if !k{return no,false}
    for{more,k:=it.HasNext();if !k{return no,false};if !more{break};v,k:=it.Next();if !k{return no,false};fresh,k:=seen.Add(v);if !k||fresh&&!builder.AddOne(v){return no,false}}
    result,k:=builder.Result();return SourceDomainSeqVector(result),k
}
func sourceDomainInstanceFilter[A any](src SourceDomainSeq[A],f func(A)(bool,bool))(SourceDomainSeq[A],bool){
    var no SourceDomainSeq[A];if !src.known()||f==nil{return no,false}
    if src.list.Known(){v,k:=sourcewriterlist.FilterQualified(src.list,f);return SourceDomainSeqList(v),k}
    v,k:=sourceChopperVectorFilter(src.vector,f);return SourceDomainSeqVector(v),k
}
