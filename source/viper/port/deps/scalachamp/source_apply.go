// Scala 2.13.18 Map/HashMap actual selected apply, Apache-2.0.
// Only known successful selected source key; missing/exception held.
package scalachamp
import "gobra-direct/viper/deps/sourceoption"
func sourceApplyMapNode[K,V any](n *mapNode[K,V],ops *MapOps[K,V],k K,raw uint32,shift uint)(V,bool){
 var no V
 if n==nil{return no,false}
 h:=improve(raw)
 if n.collision{
    // HashCollisionMapNode.apply invokes actual get(...).getOrElse.
    if n.collisionHash!=h{return no,false}
    i,known:=mapCollisionIndex(n,ops,k);if !known||i<0{return no,false}
    value:=sourceoption.Some(n.data[i].entry.Value);return value.Get(),true
 }
 bit:=slot(h,shift)
 if n.dataMap&bit!=0{
    d:=n.data[index(n.dataMap,bit)]
    eq,known:=ops.keys.equal(k,d.entry.Key);if !known||!eq{return no,false}
    return d.entry.Value,true
 }
 if n.nodeMap&bit!=0{return sourceApplyMapNode(n.children[index(n.nodeMap,bit)],ops,k,raw,shift+5)}
 return no,false
}
func(m Map[K,V])ApplyQualified(k K)(V,bool){
 var no V
 if !m.Valid(){return no,false}
 if !m.hashed{
    i,k2:=m.smallIndex(k);if !k2||i<0{return no,false};return m.small[i].Value,true
 }
 raw,known:=m.ops.keys.hash(k);if !known{return no,false}
 return sourceApplyMapNode(m.root,m.ops,k,raw,0)
}
