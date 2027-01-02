// Scala 2.13.18 mutable.HashSet.scala original iterator and foreach.
// Copyright EPFL/Lightbend; Apache 2.0. Selected retained source table.
package scalachamp
type SourceMutableSetIterator[K any] struct{
    self *SourceMutableSetIterator[K]
    owner *SourceDistinctSet[K]
    index,length int
    node *groupNode[K,struct{}]
}
func (s *SourceDistinctSet[K])Known()bool{return s!=nil&&s.self==s&&s.seen!=nil&&s.seen.keys.valid()}
func (s *SourceDistinctSet[K])Len()int{if !s.Known(){return 0};return s.seen.size}
func NewSourceMutableSetIterator[K any](s *SourceDistinctSet[K])(*SourceMutableSetIterator[K],bool){
    if !s.Known(){return nil,false}
    // Always fresh HashSetIterator even empty; original len captured.
    i:=&SourceMutableSetIterator[K]{owner:s,length:len(s.seen.table)};i.self=i;return i,true
}
func(i *SourceMutableSetIterator[K])HasNext()(bool,bool){
    if i==nil||i.self!=i||!i.owner.Known(){return false,false}
    if i.node!=nil{return true,true}
    for i.index<i.length{
        if i.index>=len(i.owner.seen.table){return false,false}
        n:=i.owner.seen.table[i.index];i.index++
        if n!=nil{i.node=n;return true,true}
    }
    return false,true
}
func(i *SourceMutableSetIterator[K])Next()(K,bool){
    var no K;more,k:=i.HasNext();if !k||!more{return no,false}
    // Original extract(node) before node=node.next.
    key:=i.node.key;i.node=i.node.next;return key,true
}
func(s *SourceDistinctSet[K])ForEach(f func(K)bool)bool{
    if !s.Known()||f==nil{return false}
    // Original foreach captures length and rereads current bucket
    // after preceding callback; Node.foreach independently rereads
    // next after callback, not before as iterator.next does.
    length:=len(s.seen.table)
    for i:=0;i<length;i++{
        if i>=len(s.seen.table){return false}
        for n:=s.seen.table[i];n!=nil;{if !f(n.key){return false};n=n.next}
    }
    return true
}
