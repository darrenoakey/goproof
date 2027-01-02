// Scala 2.13.18 List.from(v): Nil.prependedAll nonList/nonListBuffer,
// knownSize==0 identity or actual ArraySeq iterator cons chain.
package sourcearrayseq
import "gobra-direct/viper/deps/sourcewriterlist"
func SourceArrayToList[A any](v ArraySeq[A])(sourcewriterlist.List[A],bool){
 if !v.Known(){return sourcewriterlist.List[A]{},false}
 if v.Len()==0{return sourcewriterlist.Nil[A](),true}
 it:=sourceArrayIteratorOf(v)
 return sourcewriterlist.FromIteratorQualified(func()(A,bool,bool){var zero A;if !it.hasNext(){return zero,false,true};x,k:=it.next();return x,k,k})
}
