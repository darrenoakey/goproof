// Selected Scala immutable List/Vector.flatMap(Set) and
// Map.values View.FlatMap selected actual source iterator families.
// Physical materialization and larger source Vectors held.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceDomainFittingVectorFlatMapSet[A,B any](src sourcewritervec.SourceWriterEffectVector[A],f func(A)(scalachamp.Set[B],bool))(sourcewritervec.SourceWriterEffectVector[B],bool){
    var no sourcewritervec.SourceWriterEffectVector[B]
    if f==nil{return no,false}
    b,k:=sourcewritervec.NewSourceFittingVectorBuilder[A,B](src);if !k{return no,false}
    if src.Len()==0{return b.Result()}
    outer,k:=sourcewritervec.NewSourceFittingVectorIterator(src);if !k{return no,false}
    for{
        more,k:=outer.HasNext();if !k{return no,false};if !more{break}
        a,k:=outer.Next();if !k{return no,false};v,k:=f(a);if !k||!v.Valid(){return no,false}
        // Original VectorBuilder.addAll(nonvector) inherited
        // Growable.addAll actual source Set iterator then addOne.
        it,k:=scalachamp.NewSourceSetIterator(v);if !k{return no,false}
        for{more,k:=it.HasNext();if !k{return no,false};if !more{break};x,k:=it.Next();if !k||!b.AddOne(x){return no,false}}
    }
    return b.Result()
}
func sourceDomainSeqFlatMapSet[A,B any](src SourceDomainSeq[A],f func(A)(scalachamp.Set[B],bool))(SourceDomainSeq[B],bool){
    var no SourceDomainSeq[B];if !src.known()||f==nil{return no,false}
    if src.list.Known(){v,k:=sourcewriterlist.FlatMapSetIteratorQualified(src.list,f);return SourceDomainSeqList(v),k}
    v,k:=sourceDomainFittingVectorFlatMapSet(src.vector,f);return SourceDomainSeqVector(v),k
}
func sourceDomainSetAppendSeq[A any](left scalachamp.Set[A],right SourceDomainSeq[A])(scalachamp.Set[A],bool){
    if !right.known(){return scalachamp.Set[A]{},false}
    return scalachamp.ConcatNonemptyOrdinaryIterator(left,func()(func()(bool,bool),func()(A,bool),bool){
        it,k:=sourceOpenDomainSeqIterator(right);if !k{return nil,nil,false};return it.hasNext,it.next,true
    })
}
type sourceDomainMapValueFlatIterator struct{
    outer *scalachamp.SourceMapValueIterator[*TypeVar,Type]
    current *scalachamp.SourceSetIterator[Type]
    status int
    apply func(Type)(scalachamp.Set[Type],bool)
}
func(i *sourceDomainMapValueFlatIterator)hasNext()(bool,bool){
    if i.status!=-1{return i.status==1,true}
    for{
        // Original cur initially canonical Iterator.empty.
        if i.current!=nil{more,k:=i.current.HasNext();if !k{return false,false};if more{i.status=1;return true,true}}
        pending,k:=i.outer.HasNext();if !k{return false,false}
        if !pending{i.status=0;i.current=nil;return false,true}
        // Original nextCur first always clears current, then outer
        // next and complete callback before obtaining actual inner iterator.
        i.current=nil;v,k:=i.outer.Next();if !k{return false,false}
        set,k:=i.apply(v);if !k{return false,false}
        i.current,k=scalachamp.NewSourceSetIterator(set);if !k{return false,false};i.status=-1
    }
}
func(i *sourceDomainMapValueFlatIterator)next()(Type,bool){
    more,k:=i.hasNext();if !k||!more{return nil,false};i.status=-1;return i.current.Next()
}
func sourceDomainMapValuesFlatMap(m scalachamp.Map[*TypeVar,Type],f func(Type)(scalachamp.Set[Type],bool))(sourcewriterlist.List[Type],bool){
    var no sourcewriterlist.List[Type]
    if !m.Valid()||f==nil{return no,false}
    // Original Map.values generic Iterable / View.FlatMap knownSize0
    // early List.from, positive direct Map values iterator and cached
    // standard Iterator.flatMap before List.from cons builder.
    if m.Len()==0{return sourcewriterlist.Nil[Type](),true}
    it,k:=scalachamp.NewSourceMapValueIterator(m);if !k{return no,false}
    flat:=&sourceDomainMapValueFlatIterator{outer:it,status:-1,apply:f}
    return sourcewriterlist.FromIteratorQualified(func()(Type,bool,bool){more,k:=flat.hasNext();if !k||!more{return nil,false,k};v,k:=flat.next();return v,k,k})
}
