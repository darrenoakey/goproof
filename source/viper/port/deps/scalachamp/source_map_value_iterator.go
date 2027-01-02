// Scala2.13.18 immutable Map.scala/HashMap.scala/ChampCommon.scala
// selected valuesIterator, same actual CHAMP traversal as MapValueIterator.
// EPFL and Lightbend, Inc. dba Akka; Apache-2.0 source.
package scalachamp
type SourceMapValueIterator[K,V any]struct{
 self *SourceMapValueIterator[K,V]
 owner Map[K,V]
 current int
 currentValueCursor,currentValueLength int
 currentValueNode *mapNode[K,V]
 currentStackLevel int
 nodeCursorsAndLengths []int
 nodes []*mapNode[K,V]
}
func NewSourceMapValueIterator[K,V any](m Map[K,V])(*SourceMapValueIterator[K,V],bool){
 if !m.Valid(){return nil,false}
 it:=&SourceMapValueIterator[K,V]{owner:m,currentStackLevel:-1};it.self=it
 if !m.hashed||m.Len()==0{return it,true}
 root:=m.root;if root==nil{return nil,false}
 if len(root.children)!=0&&!it.push(root){return nil,false};if len(root.data)!=0{it.setup(root)};return it,true
}
func(it *SourceMapValueIterator[K,V])setup(n *mapNode[K,V]){it.currentValueNode=n;it.currentValueCursor=0;it.currentValueLength=len(n.data)}
func(it *SourceMapValueIterator[K,V])push(n *mapNode[K,V])bool{
 if it.nodeCursorsAndLengths==nil{it.nodeCursorsAndLengths=make([]int,14);it.nodes=make([]*mapNode[K,V],7)}
 it.currentStackLevel++;if it.currentStackLevel>=len(it.nodes){return false};i:=it.currentStackLevel*2
 it.nodes[it.currentStackLevel]=n;it.nodeCursorsAndLengths[i]=0;it.nodeCursorsAndLengths[i+1]=len(n.children);return true
}
func(it *SourceMapValueIterator[K,V])search()(bool,bool){
 for it.currentStackLevel>=0{
    i:=it.currentStackLevel*2;cursor,length:=it.nodeCursorsAndLengths[i],it.nodeCursorsAndLengths[i+1]
    if cursor<length{it.nodeCursorsAndLengths[i]++;n:=it.nodes[it.currentStackLevel].children[cursor];if len(n.children)!=0&&!it.push(n){return false,false};if len(n.data)!=0{it.setup(n);return true,true}}else{it.currentStackLevel--}
 };return false,true
}
func(it *SourceMapValueIterator[K,V])HasNext()(bool,bool){
 if it==nil||it.self!=it||!it.owner.Valid(){return false,false}
 if !it.owner.hashed{return it.current<len(it.owner.small),true};if it.currentValueCursor<it.currentValueLength{return true,true};return it.search()
}
func(it *SourceMapValueIterator[K,V])Next()(V,bool){
 var zero V;if it==nil||it.self!=it||!it.owner.Valid(){return zero,false}
 if !it.owner.hashed{
    // Map2–4 next dispatch directly on i; Map1 singleton and Map0
    // logical empty use selected hasNext/next admission only.
    if it.current>=len(it.owner.small){return zero,false};v:=it.owner.small[it.current].Value;it.current++;return v,true
 }
 more,k:=it.HasNext();if !k||!more{return zero,false};v:=it.currentValueNode.data[it.currentValueCursor].entry.Value;it.currentValueCursor++;return v,true
}
