// Scala 2.13.18 ArraySeq and original ArrayBuffer builder, Scala license.
// Selected bounded reference-array logical backing only.
package sourcearrayseq
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceArrayIterator[A any] struct{array ArraySeq[A];pos,length int}
func sourceArrayIteratorOf[A any](v ArraySeq[A])*sourceArrayIterator[A]{return &sourceArrayIterator[A]{array:v,length:v.Len()}}
func(i *sourceArrayIterator[A])hasNext()bool{return i.pos<i.length}
func(i *sourceArrayIterator[A])next()(A,bool){
    var zero A;if i.pos>=i.array.Len(){return zero,false}
    v,k:=i.array.At(i.pos);if !k{return zero,false};i.pos++;return v,true
}
type sourceArrayBufferBuilder struct{array []any;size int;mutation int32}
func sourceArrayBuilder()*sourceArrayBufferBuilder{return &sourceArrayBufferBuilder{array:make([]any,16)}}
func(b *sourceArrayBufferBuilder)addOne(x any)bool{
    b.mutation++;newSize:=b.size+1
    if len(b.array)<=newSize-1{return false} // wider growth held
    b.size=newSize;b.array[newSize-1]=x;return true
}
func sourceArrayBuilderResult[A any](b *sourceArrayBufferBuilder)(ArraySeq[A],bool){
    // Actual mapResult obtains ArrayBuffer result; toArray knownSize then
    // fresh destination and copyToArray. unsafeWrapArray ofRef always fresh.
    if b==nil||b.size<0||b.size>len(b.array){return ArraySeq[A]{},false}
    dest:=make([]any,b.size);if b.size>0{copy(dest,b.array[:b.size])}
    return ArraySeq[A]{owner:&sourceArray{values:dest}},true
}
// Only selected actual positive varargs of two reference elements,
// original Predef.wrapRefArray does not clone the fresh supplied array.
// Actual class/array occurrence authority remains required.
func WrapSourceRefPair[A any](left,right A,witness func(A,A)bool)(ArraySeq[A],bool){
    if witness==nil||!witness(left,right){return ArraySeq[A]{},false}
    values:=[]any{left,right};return ArraySeq[A]{owner:&sourceArray{values:values}},true
}
func FlatMapListStrict[A,B any](v ArraySeq[A],factory func()bool,f func(A)(sourcewriterlist.List[B],bool))(ArraySeq[B],bool){
    if !v.Known()||factory==nil||f==nil||!factory(){return ArraySeq[B]{},false}
    // Original ArraySeq.untagged.newBuilder, then actual iterator.
    b:=sourceArrayBuilder();it:=sourceArrayIteratorOf(v)
    for it.hasNext(){
        x,k:=it.next();if !k{return ArraySeq[B]{},false}
        list,k:=f(x);if !k||!list.Known(){return ArraySeq[B]{},false}
        // Actual non-ArrayBuffer Growable.addAll iterator.
        inner,k:=sourcewriterlist.NewSourceListIterator(list);if !k{return ArraySeq[B]{},false}
        for{more,k:=inner.HasNext();if !k{return ArraySeq[B]{},false};if !more{break};x,k:=inner.Next();if !k||!b.addOne(x){return ArraySeq[B]{},false}}
    }
    return sourceArrayBuilderResult[B](b)
}
func FilterNotStrict[A any](v ArraySeq[A],factory func()bool,f func(A)(bool,bool))(ArraySeq[A],bool){
    if !v.Known()||factory==nil||f==nil||!factory(){return ArraySeq[A]{},false}
    // Actual newSpecificBuilder uses receiver.elemTag; mandatory
    // authority covers original factory/ClassTag/delegates.
    b:=sourceArrayBuilder();it:=sourceArrayIteratorOf(v)
    for it.hasNext(){x,k:=it.next();if !k{return ArraySeq[A]{},false};skip,k:=f(x);if !k{return ArraySeq[A]{},false};if !skip&&!b.addOne(x){return ArraySeq[A]{},false}}
    return sourceArrayBuilderResult[A](b)
}
func DistinctStrict[A any](v ArraySeq[A],factory func()bool,newSeen func()(func(A)(bool,bool),bool))(ArraySeq[A],bool){
    if !v.Known()||factory==nil||newSeen==nil||!factory(){return ArraySeq[A]{},false}
    b:=sourceArrayBuilder();add,k:=newSeen();if !k||add==nil{return ArraySeq[A]{},false}
    it:=sourceArrayIteratorOf(v)
    for it.hasNext(){x,k:=it.next();if !k{return ArraySeq[A]{},false};added,k:=add(x);if !k{return ArraySeq[A]{},false};if added&&!b.addOne(x){return ArraySeq[A]{},false}}
    return sourceArrayBuilderResult[A](b)
}
// Original selected one-element reference varargs: actual producer
// supplies fresh array and Predef.wrapRefArray uses same logical element.
func WrapSourceRefOne[A any](value A,witness func(A)bool)(ArraySeq[A],bool){
 if witness==nil||!witness(value){return ArraySeq[A]{},false}
 return ArraySeq[A]{owner:&sourceArray{values:[]any{value}}},true
}
