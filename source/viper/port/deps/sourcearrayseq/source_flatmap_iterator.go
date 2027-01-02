// Scala 2.13.18 immutable ArraySeq selected strict flatMap with
// actual non-ArrayBuffer source suffix iterator, original Scala license.
package sourcearrayseq
func FlatMapIteratorStrict[A,B any](v ArraySeq[A],factory func()bool,open func(A)(func()(bool,bool),func()(B,bool),bool))(ArraySeq[B],bool){
 if !v.Known()||factory==nil||open==nil||!factory(){return ArraySeq[B]{},false}
 b:=sourceArrayBuilder();outer:=sourceArrayIteratorOf(v)
 for outer.hasNext(){
  x,k:=outer.next();if !k{return ArraySeq[B]{},false}
  hasNext,next,k:=open(x);if !k||hasNext==nil||next==nil{return ArraySeq[B]{},false}
  // Original nonbuffer Growable.addAll before next outer occurrence.
  for{more,k:=hasNext();if !k{return ArraySeq[B]{},false};if !more{break};a,k:=next();if !k||!b.addOne(a){return ArraySeq[B]{},false}}
 }
 return sourceArrayBuilderResult[B](b)
}
func ForeachSourceIterator[A any](v ArraySeq[A],f func(A)bool)bool{
 if !v.Known()||f==nil{return false};it:=sourceArrayIteratorOf(v)
 for it.hasNext(){a,k:=it.next();if !k||!f(a){return false}}
 return true
}
