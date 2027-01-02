// Scala 2.13.18 immutable Map.scala, HashMap.scala, ChampCommon.scala,
// collection Map.scala keys/keySet and concrete keysIterator.
// Upstream EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package scalachamp
type SourceMapKeySet[K,V any]struct{self *SourceMapKeySet[K,V];owner Map[K,V];emptyHash bool}
func NewSourceMapKeySet[K,V any](m Map[K,V])(*SourceMapKeySet[K,V],bool){
 if !m.Valid(){return nil,false};s:=&SourceMapKeySet[K,V]{owner:m,emptyHash:m.hashed&&m.Len()==0};s.self=s;return s,true
}
type SourceMapKeyIterator[K,V any]struct{
 self *SourceMapKeyIterator[K,V]
 view *SourceMapKeySet[K,V]
 current int
 currentValueCursor,currentValueLength int
 currentValueNode *mapNode[K,V]
 currentStackLevel int
 nodeCursorsAndLengths []int
 nodes []*mapNode[K,V]
}
func(s *SourceMapKeySet[K,V])Iterator()(*SourceMapKeyIterator[K,V],bool){
 if s==nil||s.self!=s||!s.owner.Valid(){return nil,false}
 it:=&SourceMapKeyIterator[K,V]{view:s,currentStackLevel:-1};it.self=it
 if !s.owner.hashed||s.emptyHash{return it,true}
 root:=s.owner.root;if root==nil{return nil,false}
 if len(root.children)!=0&&!it.push(root){return nil,false};if len(root.data)!=0{it.setup(root)};return it,true
}
func(it *SourceMapKeyIterator[K,V])setup(n *mapNode[K,V]){it.currentValueNode=n;it.currentValueCursor=0;it.currentValueLength=len(n.data)}
func(it *SourceMapKeyIterator[K,V])push(n *mapNode[K,V])bool{
 if it.nodeCursorsAndLengths==nil{it.nodeCursorsAndLengths=make([]int,14);it.nodes=make([]*mapNode[K,V],7)}
 it.currentStackLevel++;if it.currentStackLevel>=len(it.nodes){return false};i:=it.currentStackLevel*2
 it.nodes[it.currentStackLevel]=n;it.nodeCursorsAndLengths[i]=0;it.nodeCursorsAndLengths[i+1]=len(n.children);return true
}
func(it *SourceMapKeyIterator[K,V])search()(bool,bool){
 for it.currentStackLevel>=0{
    i:=it.currentStackLevel*2;cursor,length:=it.nodeCursorsAndLengths[i],it.nodeCursorsAndLengths[i+1]
    if cursor<length{it.nodeCursorsAndLengths[i]++;n:=it.nodes[it.currentStackLevel].children[cursor];if len(n.children)!=0&&!it.push(n){return false,false};if len(n.data)!=0{it.setup(n);return true,true}}else{it.currentStackLevel--}
 };return false,true
}
func(it *SourceMapKeyIterator[K,V])HasNext()(bool,bool){
 if it==nil||it.self!=it||it.view==nil||it.view.self!=it.view{return false,false}
 if !it.view.owner.hashed{return it.current<len(it.view.owner.small),true};if it.currentValueCursor<it.currentValueLength{return true,true};return it.search()
}
func(it *SourceMapKeyIterator[K,V])Next()(K,bool){
 var zero K;if it==nil||it.self!=it||it.view==nil{return zero,false}
 if !it.view.owner.hashed{
    // Map2–4 next dispatch directly on i; Map1 singleton and Map0
    // logical empty use selected hasNext/next admission only.
    if it.current>=len(it.view.owner.small){return zero,false};v:=it.view.owner.small[it.current].Key;it.current++;return v,true
 }
 more,k:=it.HasNext();if !k||!more{return zero,false};v:=it.currentValueNode.data[it.currentValueCursor].entry.Key;it.currentValueCursor++;return v,true
}
