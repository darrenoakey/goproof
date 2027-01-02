// Scala 2.13.18 immutable Set.scala, HashSet.scala and ChampCommon.scala.
// Upstream EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// Selected retained immutable compact Set and HashSet forward iterators.
package scalachamp
type SourceSetIterator[A any]struct{
 self *SourceSetIterator[A]
 owner Set[A]
 current,remainder int
 currentValueCursor,currentValueLength int
 currentValueNode *node[A]
 currentStackLevel int
 nodeCursorsAndLengths []int
 nodes []*node[A]
}
func NewSourceSetIterator[A any](s Set[A])(*SourceSetIterator[A],bool){
 if !s.Valid(){return nil,false}
 it:=&SourceSetIterator[A]{owner:s,currentStackLevel:-1};it.self=it
 if !s.hashed{it.remainder=len(s.small);return it,true}
 // HashSet.iterator empty returns the logical empty singleton;
 // no Champ arrays/stack for empty or root payload-only.
 if s.root==nil{return it,true}
 if len(s.root.children)!=0&&!it.push(s.root){return nil,false}
 if len(s.root.data)!=0{it.setup(s.root)}
 return it,true
}
func(it *SourceSetIterator[A])setup(n *node[A]){it.currentValueNode=n;it.currentValueCursor=0;it.currentValueLength=len(n.data)}
func(it *SourceSetIterator[A])push(n *node[A])bool{
 if it.nodeCursorsAndLengths==nil{it.nodeCursorsAndLengths=make([]int,14);it.nodes=make([]*node[A],7)} // actual ceil(32/5)
 it.currentStackLevel++;if it.currentStackLevel>=len(it.nodes){return false}
 i:=it.currentStackLevel*2;it.nodes[it.currentStackLevel]=n;it.nodeCursorsAndLengths[i]=0;it.nodeCursorsAndLengths[i+1]=len(n.children);return true
}
func(it *SourceSetIterator[A])search()(bool,bool){
 for it.currentStackLevel>=0{
    i:=it.currentStackLevel*2;cursor,length:=it.nodeCursorsAndLengths[i],it.nodeCursorsAndLengths[i+1]
    if cursor<length{
       it.nodeCursorsAndLengths[i]++;n:=it.nodes[it.currentStackLevel].children[cursor]
       if len(n.children)!=0&&!it.push(n){return false,false}
       if len(n.data)!=0{it.setup(n);return true,true}
    }else{it.currentStackLevel--}
 };return false,true
}
func(it *SourceSetIterator[A])HasNext()(bool,bool){
 if it==nil||it.self!=it||!it.owner.Valid(){return false,false}
 if !it.owner.hashed{return it.remainder>0,true}
 if it.currentValueCursor<it.currentValueLength{return true,true};return it.search()
}
func(it *SourceSetIterator[A])Next()(A,bool){
 var zero A;more,k:=it.HasNext();if !k||!more{return zero,false}
 if !it.owner.hashed{a:=it.owner.small[it.current];it.current++;it.remainder--;return a,true}
 a:=it.currentValueNode.data[it.currentValueCursor].value;it.currentValueCursor++;return a,true
}
