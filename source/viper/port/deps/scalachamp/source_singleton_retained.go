// Technical view of a retained source Map singleton field. No original
// hash/equality/iterator or fresh source tuple occurrence is invoked.
package scalachamp
func SourceMapSingletonRetained[K,V any](m Map[K,V])(K,V,bool){
 var key K;var value V
 if !m.Valid()||m.Len()!=1{return key,value,false}
 if !m.hashed{return m.small[0].Key,m.small[0].Value,true}
 root:=m.root
 if root==nil||len(root.data)!=1||len(root.children)!=0||root.nodeMap!=0{return key,value,false}
 e:=root.data[0].entry;return e.Key,e.Value,true
}
