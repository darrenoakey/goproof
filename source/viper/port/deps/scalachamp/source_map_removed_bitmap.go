// Scala 2.13.18 immutable HashMap.scala159–162,863–909 and
// Map.scala275,355,460,582. EPFL and Lightbend Apache License 2.0.
// Selected actual persistent bitmap removal, compact Map0–4 and
// logical empty HashMap. Full hash-collision node branch held.
package scalachamp
func sourceMapRemovedBitmap[K,V any](n *mapNode[K,V],ops *MapOps[K,V],key K,hash uint32,shift uint)(*mapNode[K,V],bool){
 if n==nil{return nil,true}
 if n.collision{return nil,false}
 bit:=slot(hash,shift)
 if n.dataMap&bit!=0{
  i:=index(n.dataMap,bit);if i>=len(n.data){return nil,false};d:=n.data[i]
  // Original removed uses stored-key == queried key, unlike get.
  equal,k:=ops.keys.equal(d.entry.Key,key);if !k{return nil,false};if !equal{return n,true}
  if len(n.data)==2&&len(n.children)==0{
   // Original singleton created at root position when below root,
   // then escalated or inlined during recursive return.
   rem:=n.data[1-i];dm:=n.dataMap^bit;if shift!=0{dm=slot(hash,0)}
   return &mapNode[K,V]{dataMap:dm,data:[]mapItem[K,V]{rem},size:1,cached:improve(rem.raw)},true
  }
  // Actual copyAndRemoveValue with original cached hash subtraction.
  if n.size==1{return nil,true}
  return &mapNode[K,V]{dataMap:n.dataMap^bit,nodeMap:n.nodeMap,data:removeAt(n.data,i),children:n.children,size:n.size-1,cached:n.cached-hash},true
 }
 if n.nodeMap&bit==0{return n,true}
 i:=index(n.nodeMap,bit);if i>=len(n.children){return nil,false};old:=n.children[i]
 if old==nil{return nil,false}
 next,k:=sourceMapRemovedBitmap(old,ops,key,hash,shift+5);if !k{return nil,false}
 if next==old{return n,true}
 size:=mapSize(next)
 if size==1{
  if n.size==old.size{return next,true}
  if next.collision||len(next.data)!=1||len(next.children)!=0{return nil,false}
  d:=next.data[0];di:=index(n.dataMap,bit)
  return &mapNode[K,V]{dataMap:n.dataMap|bit,nodeMap:n.nodeMap^bit,data:insertAt(n.data,di,d),children:removeAt(n.children,i),size:n.size-old.size+1,cached:n.cached-old.cached+next.cached},true
 }
 if size>1{return &mapNode[K,V]{dataMap:n.dataMap,nodeMap:n.nodeMap,data:n.data,children:replaceAt(n.children,i,next),size:n.size-old.size+size,cached:n.cached-old.cached+next.cached},true}
 // Original zero child branch keeps this.
 return n,true
}
func(m Map[K,V])RemovedQualified(key K)(Map[K,V],bool){
 if !m.Valid(){return Map[K,V]{},false}
 if !m.hashed{
  i,k:=m.smallIndex(key);if !k{return Map[K,V]{},false}
  if i>=0{m.small=removeAt(m.small,i)};return m,true
 }
 raw,k:=m.ops.keys.hash(key);if !k{return Map[K,V]{},false}
 root,k:=sourceMapRemovedBitmap(m.root,m.ops,key,improve(raw),0);if !k{return Map[K,V]{},false}
 m.root=root;return m,true
}
