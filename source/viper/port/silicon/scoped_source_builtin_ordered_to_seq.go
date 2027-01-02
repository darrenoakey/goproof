// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual InsertionOrderedSet concat with List suffix and immutable
// Seq.from -> List.from -> Nil.prependedAll ordinary iterable branch.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceBuiltinOrderedConcatList[A any](left *sourceBuiltinOrderedSet[A],suffix sourcewriterlist.List[A])(*sourceBuiltinOrderedSet[A],bool){
 if !left.known()||!suffix.Known(){return nil,false}
 // Original StrictOptimizedSetOps.concat captures coll then opens
 // actual suffix iterator and independent incl per occurrence.
 result:=left
 it,k:=sourcewriterlist.NewSourceListIterator(suffix);if !k{return nil,false}
 for{more,k:=it.HasNext();if !k{return nil,false};if !more{return result,true};v,k:=it.Next();if !k{return nil,false};result,k=result.incl(v);if !k{return nil,false}}
}
func sourceBuiltinOrderedToSeq[A any](s *sourceBuiltinOrderedSet[A],seqModule func()bool)(sourcewriterlist.List[A],bool){
 var no sourcewriterlist.List[A]
 if !s.known()||seqModule==nil||!seqModule(){return no,false}
 // Original knownSize zero shortcut in Nil.prependedAll, positive
 // non-List ordinary Iterable actual iterator and complete cons chain.
 if s.elements.size==0{return sourcewriterlist.Nil[A](),true}
 it,k:=s.iterator();if !k{return no,false}
 return sourcewriterlist.FromIteratorQualified(func()(A,bool,bool){
  var zero A;more,k:=it.hasNext();if !k||!more{return zero,more,k};v,k:=it.next();return v,true,k
 })
}
