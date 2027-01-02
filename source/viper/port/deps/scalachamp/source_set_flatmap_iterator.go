// Scala 2.13.18 immutable Set/HashSet and StrictOptimizedIterableOps.
// Copyright EPFL and Lightbend. Apache 2.0.
// Actual selected Set.flatMap via strict builder and source iterators.
package scalachamp
func(b *Builder[A])AddSetIterator(xs Set[A])bool{
    if b==nil||!b.state.Valid()||!xs.Valid()||xs.ops!=b.state.ops{return false}
    s:=b.state
    if s.hashed&&xs.hashed{
        // Actual HashSetBuilder.addAll(HashSet) constructs ChampBaseIterator
        // and reads original hash then value, updates before cursor++.
        it,k:=NewSourceSetIterator(xs);if !k{return false}
        for{
            more,k:=it.HasNext();if !k{return false};if !more{break}
            n,c:=it.currentValueNode,it.currentValueCursor
            if n==nil||c<0||c>=len(n.data){return false}
            raw:=n.data[c].raw;value:=n.data[c].value
            s,k=s.putItem(item[A]{value:value,raw:raw},true);if !k{return false}
            it.currentValueCursor++
        }
        b.state=s;return true
    }
    // Generic SetBuilder started compact: ordinary iterator addOne
    // for this entire input even if it promotes mid-addAll.
    // HashSetBuilder(non-HashSet) uses the same iterator/addOne.
    it,k:=NewSourceSetIterator(xs);if !k{return false}
    for{more,k:=it.HasNext();if !k{return false};if !more{break};v,k:=it.Next();if !k||!b.Add(v){return false}}
    return true
}
func FlatMapSetIterator[A,B any](src Set[A],ops *Ops[B],f func(A)(Set[B],bool))(Set[B],bool){
    var no Set[B]
    if !src.Valid()||f==nil{return no,false}
    // Generic EmptySet inherits View.FlatMap knownSize0 -> Set.from
    // canonical empty without opening either iterator or builder.
    if !src.hashed&&src.Len()==0{return Empty(ops,SetFactory)}
    b,k:=NewBuilder(ops,src.Factory());if !k{return no,false}
    it,k:=NewSourceSetIterator(src);if !k{return no,false}
    for{
        more,k:=it.HasNext();if !k{return no,false};if !more{break}
        item,k:=it.Next();if !k{return no,false}
        inner,k:=f(item);if !k||!b.AddSetIterator(inner){return no,false}
    }
    return b.Result(),true
}
// Selected original Iterator.ConcatIterator with one by-name suffix.
// Underlying plain Set iterators cannot be nested ConcatIterators.
type sourceSetConcatIteratorCell[A any]struct{suffix Set[A];tail *sourceSetConcatIteratorCell[A]}
type sourceSetConcatIterator[A any]struct{
    current *SourceSetIterator[A]
    tail,last *sourceSetConcatIteratorCell[A]
    checked bool
}
func(i *sourceSetConcatIterator[A])hasNext()(bool,bool){
    if i.checked{return true,true};if i.current==nil{return false,true}
    more,k:=i.current.HasNext();if !k{return false,false};if more{i.checked=true;return true,true}
    for{
        if i.tail==nil{i.current=nil;i.last=nil;return false,true}
        // Original headIterator demand BEFORE tail/last advancement.
        i.current,k=NewSourceSetIterator(i.tail.suffix);if !k{return false,false}
        if i.last==i.tail{i.last=i.last.tail};i.tail=i.tail.tail
        more,k=i.current.HasNext();if !k{return false,false};if more{i.checked=true;return true,true}
    }
}
func(i *sourceSetConcatIterator[A])next()(A,bool){
    var no A;more,k:=i.hasNext();if !k||!more{return no,false};i.checked=false;return i.current.Next()
}
func CompactSetConcatIterator[A any](left,right Set[A])(Set[A],bool){
    var no Set[A]
    if !left.Valid()||!right.Valid()||left.ops!=right.ops||left.hashed{return no,false}
    if left.Len()==0{
        // Original generic EmptySet.concat via View.Concat, knownSize
        // zero iff both empty. Otherwise new Set builder before actual
        // source iterator; left is canonical empty, right traversed in
        // original order, no concrete Set.from reuse shortcut.
        if right.Len()==0{return left,true}
        b,k:=NewBuilder(left.ops,SetFactory);if !k{return no,false}
        prefix,k:=NewSourceSetIterator(left);if !k{return no,false}
        cell:=&sourceSetConcatIteratorCell[A]{suffix:right}
        it:=&sourceSetConcatIterator[A]{current:prefix,tail:cell,last:cell}
        for{more,k:=it.hasNext();if !k{return no,false};if !more{break};v,k:=it.next();if !k||!b.Add(v){return no,false}}
        return b.Result(),true
    }
    // StrictOptimizedSetOps.concat stores receiver then opens suffix
    // iterator and repeatedly incl, even if it later promotes to HashSet.
    result:=left;it,k:=NewSourceSetIterator(right);if !k{return no,false}
    for{more,k:=it.HasNext();if !k{return no,false};if !more{return result,true};v,k:=it.Next();if !k{return no,false};result,k=result.Add(v);if !k{return no,false}}
}
