// Scala 2.13.18 LazyList.scala652–658,1315–1326, Apache 2.0.
// Actual selected rewrite dummyVars LazyList zip retained strict args.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceAssumeArgIterator struct{seq SourceDomainSeq[Exp];list sourcewriterlist.List[Exp];index int}
func newSourceAssumeArgIterator(s SourceDomainSeq[Exp])(*sourceAssumeArgIterator,bool){
 if !s.known(){return nil,false}
 return &sourceAssumeArgIterator{seq:s,list:s.list},true
}
func(x *sourceAssumeArgIterator)hasNext()bool{
 if x.seq.list.Known(){return !x.list.IsEmpty()}
 return x.index<x.seq.vector.Len()
}
func(x *sourceAssumeArgIterator)next()(Exp,bool){
 if !x.hasNext(){return nil,false}
 if x.seq.list.Known(){head:=sourcewriterlist.Head(x.list);x.list=sourcewriterlist.DropOne(x.list);return head,true}
 head:=x.seq.vector.At(x.index);x.index++;return head,true
}
type sourceAssumeLazyZip struct{
 left,previous *sourceDummyTaken
 initialRight SourceDomainSeq[Exp]
 right *sourceAssumeArgIterator
 head *sourceAssumeReplacePair
 tail *sourceAssumeLazyZip
 ready,empty bool
 sentinel byte
}
var sourceAssumeLazyZipEmpty=&sourceAssumeLazyZip{ready:true,empty:true,sentinel:1}
func sourceNewAssumeLazyZip(left *sourceDummyTaken,right SourceDomainSeq[Exp])(*sourceAssumeLazyZip,bool){
 if left==nil||!right.known(){return nil,false}
 if left==sourceDummyEmpty{return sourceAssumeLazyZipEmpty,true}
 // Actual right.knownSize==0 for Nil or Vector0; positive List
 // unknown size doesn't require traversing or building an iterator.
 if right.list.Known(){if right.list.IsEmpty(){return sourceAssumeLazyZipEmpty,true}}else if right.vector.Len()==0{return sourceAssumeLazyZipEmpty,true}
 return &sourceAssumeLazyZip{left:left,initialRight:right},true
}
func(x *sourceAssumeLazyZip)force()bool{
 if x==nil{return false}
 if x.ready{return true}
 left:=x.left
 right:=x.right
 if right==nil{
    var known bool
    right,known=newSourceAssumeArgIterator(x.initialRight);if !known{return false}
 }
 if x.previous!=nil{left=x.previous.tail}
 empty,known:=left.isEmpty();if !known{return false}
 if empty||!right.hasNext(){x.ready=true;x.empty=true;return true}
 key:=left.head
 value,known:=right.next();if !known{return false}
 pair:=&sourceAssumeReplacePair{key,value}
 // Actual tail lazy closure, shared right iterator; previous left.tail
 // is not demanded until the new zipped tail is forced.
 tail:=&sourceAssumeLazyZip{previous:left,right:right}
 x.head,x.tail,x.ready=pair,tail,true
 return true
}
type sourceAssumeLazyZipIterator struct{current *sourceAssumeLazyZip}
func(x *sourceAssumeLazyZipIterator)hasNext()(bool,bool){
 if !x.current.force(){return false,false};return !x.current.empty,true
}
func(x *sourceAssumeLazyZipIterator)next()(*sourceAssumeReplacePair,bool){
 yes,known:=x.hasNext();if !known||!yes{return nil,false}
 pair:=x.current.head;x.current=x.current.tail
 return pair,true
}
func sourceAssumeLazyReplacementMap(left *sourceDummyTaken,right SourceDomainSeq[Exp])(scalachamp.Map[Exp,Exp],bool){
 var no scalachamp.Map[Exp,Exp]
 zipped,known:=sourceNewAssumeLazyZip(left,right);if !known{return no,false}
 keys,known:=scalachamp.NewOps(
    func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)},
    func(a,b Exp)(bool,bool){return sourceParsedNodeEqual(a,b)},
    func(a,b Exp)(bool,bool){if !sourceParsedProductAdmitted(a)||!sourceParsedProductAdmitted(b){return false,false};return a==b,true},
 )
 if !known{return no,false}
 ops,known:=scalachamp.NewMapOps(keys,func(a,b Exp)(bool,bool){if !sourcePureFunctionNodeOwned(a)||!sourcePureFunctionNodeOwned(b){return false,false};return a==b,true})
 if !known{return no,false}
 builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !known{return no,false}
 // Actual toMap consumes LazyList one state/pair then builder Add,
 // unlike strict List/Vector zip complete before toMap.
 iterator:=&sourceAssumeLazyZipIterator{current:zipped}
 for{
    yes,known:=iterator.hasNext();if !known{return no,false};if !yes{break}
    pair,known:=iterator.next();if !known||pair==nil||!builder.Add(pair.key,pair.value){return no,false}
 }
 return builder.Result(),true
}
