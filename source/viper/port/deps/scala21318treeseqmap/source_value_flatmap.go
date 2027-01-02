// Scala 2.13.18 original Map.values, View.FlatMap and Iterator.flatMap.
// Copyright EPFL and Lightbend, Apache License 2.0.
package scala21318treeseqmap
import "gobra-direct/viper/deps/sourcewriterlist"

type sourceValueFlatIterator[A any]struct{
 outer *SourceValueTreeSeqValues
 open func(any)(func()(bool,bool),func()(A,bool),bool)
 has func()(bool,bool)
 get func()(A,bool)
 status int
}
func(i *sourceValueFlatIterator[A])hasNext()(bool,bool){
 if i.status!=-1{return i.status==1,true}
 for{
  if i.has!=nil{more,k:=i.has();if !k{return false,false};if more{i.status=1;return true,true}}
  more,k:=i.outer.HasNext();if !k{return false,false}
  if !more{i.status=0;i.has=nil;i.get=nil;return false,true}
  // Actual Iterator.flatMap nextCur clears previous current before
  // outer next and complete callback, then actual new inner iterator.
  i.has=nil;i.get=nil
  v,k:=i.outer.Next();if !k{return false,false}
  i.has,i.get,k=i.open(v);if !k||i.has==nil||i.get==nil{return false,false}
 }
}
func(i *sourceValueFlatIterator[A])next()(A,bool){
 var no A;more,k:=i.hasNext();if !k||!more{return no,false}
 i.status=-1;return i.get()
}
func SourceValueTreeSeqMapValuesFlatMapIterator[A any](m SourceValueTreeSeqMap,open func(any)(func()(bool,bool),func()(A,bool),bool))(sourcewriterlist.List[A],bool){
 var no sourcewriterlist.List[A]
 size,k:=m.Size();if !k||open==nil{return no,false}
 // Original View.FlatMap knownSize zero early List.from.
 if size==0{return sourcewriterlist.Nil[A](),true}
 outer,k:=m.ValuesIterator();if !k{return no,false}
 i:=&sourceValueFlatIterator[A]{outer:outer,open:open,status:-1}
 return sourcewriterlist.FromIteratorQualified(func()(A,bool,bool){var no A;more,k:=i.hasNext();if !k||!more{return no,false,k};v,k:=i.next();return v,k,k})
}
