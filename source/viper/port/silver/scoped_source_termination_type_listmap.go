// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Scala 2.13.18 immutable.ListMap.scala55–74/149–166/285–327
// Apache License 2.0; actual termination bounded ListMap factory.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceTerminationListMapNode struct{empty bool;key *TypeVar;value Type;init *sourceTerminationListMapNode}
var sourceTerminationEmptyListMap=&sourceTerminationListMapNode{empty:true}
type sourceTerminationTypeListMap struct{self *sourceTerminationTypeListMap;root *sourceTerminationListMapNode;native rt.Map[*TypeVar,Type];entries []rt.Tuple2[*TypeVar,Type]}
type sourceTerminationListMapBuilder struct{aliased bool;underlying *sourceTerminationListMapNode}
func sourceTerminationListMapNodeKnown(n *sourceTerminationListMapNode)bool{
 if n==sourceTerminationEmptyListMap{return true}
 return n!=nil&&!n.empty&&n.init!=nil&&sourceDomainTypeKeyKnown(n.key)&&sourcePureFunctionNodeOwned(n.value)
}
func(b *sourceTerminationListMapBuilder)add(pair *ScopedSourceTypeBinding)bool{
 if b==nil||b.aliased||b.underlying==nil||!pair.known(){return false}
 // Actual unpublished builder stored-key equality (not the public
 // query-first immutable updated); duplicate mutates only _value.
 for cur:=b.underlying;cur!=sourceTerminationEmptyListMap;cur=cur.init{
   if !sourceTerminationListMapNodeKnown(cur){return false}
   equal,k:=SourceTypeEqual(cur.key,pair.key);if !k{return false}
   if equal{cur.value=pair.value;return true}
 }
 b.underlying=&sourceTerminationListMapNode{key:pair.key,value:pair.value,init:b.underlying};return true
}
func sourceTerminationListMapIter(root *sourceTerminationListMapNode)(sourcewriterlist.List[*ScopedSourceTypeBinding],bool){
 pairs:=sourcewriterlist.Nil[*ScopedSourceTypeBinding]()
 for cur:=root;cur!=sourceTerminationEmptyListMap;cur=cur.init{
   if !sourceTerminationListMapNodeKnown(cur){return sourcewriterlist.List[*ScopedSourceTypeBinding]{},false}
   pairs=sourcewriterlist.Cons(NewScopedSourceTypeBinding(cur.key,cur.value),pairs)
 }
 return pairs,true
}
func sourceTerminationListMap2(a,b *ScopedSourceTypeBinding)(*sourceTerminationTypeListMap,bool){
 // Original ListMap.from generic varargs, new unpublished builder,
 // consuming actual tuple inputs in order before result aliases it.
 builder:=&sourceTerminationListMapBuilder{underlying:sourceTerminationEmptyListMap}
 if !builder.add(a)||!builder.add(b){return nil,false}
 return sourceTerminationListMapResult(builder)
}
func sourceTerminationListMapFrom(pairs SourceDomainSeq[*ScopedSourceTypeBinding])(*sourceTerminationTypeListMap,bool){
 if !pairs.known(){return nil,false}
 // Actual ListMap.from generic iterable (including empty), original
 // concrete zipped tuple sequence retained, separate result demand.
 builder:=&sourceTerminationListMapBuilder{underlying:sourceTerminationEmptyListMap}
 if !sourceLibrarySeqForall(pairs,builder.add){return nil,false}
 return sourceTerminationListMapResult(builder)
}
func sourceTerminationListMapResult(builder *sourceTerminationListMapBuilder)(*sourceTerminationTypeListMap,bool){
 if builder==nil||builder.aliased||builder.underlying==nil{return nil,false}
 builder.aliased=true
 // Native compatibility projection only; no source map factory or
 // source iterator is substituted for the retained ListMap nodes.
 var raw []rt.Tuple2[*TypeVar,Type]
 for cur:=builder.underlying;cur!=sourceTerminationEmptyListMap;cur=cur.init{
   if !sourceTerminationListMapNodeKnown(cur){return nil,false}
   raw=append(raw,rt.T2(cur.key,cur.value))
 }
 for i,j:=0,len(raw)-1;i<j;i,j=i+1,j-1{raw[i],raw[j]=raw[j],raw[i]}
 out:=&sourceTerminationTypeListMap{root:builder.underlying,native:rt.MapOf(raw...),entries:raw};out.self=out
 return out,sourceTerminationListMapKnown(out)
}
func sourceTerminationListMapKnown(m *sourceTerminationTypeListMap)bool{
 if m==nil||m.self!=m||m.root==nil||len(m.entries)!=m.native.Len(){return false}
 count:=0;for cur:=m.root;cur!=sourceTerminationEmptyListMap;cur=cur.init{
   if !sourceTerminationListMapNodeKnown(cur)||count>=2{return false}
   i:=len(m.entries)-1-count;if i<0||m.entries[i].F1!=cur.key||m.entries[i].F2!=cur.value{return false};count++
 }
 return count==m.native.Len()
}
func sourceTerminationListMapGet(m *sourceTerminationTypeListMap,key *TypeVar)(sourceoption.Option[Type],bool){
 no:=sourceoption.None[Type]()
 if !sourceTerminationListMapKnown(m)||!sourceDomainTypeKeyKnown(key){return no,false}
 // Actual public immutable get query-first newest-first, fresh Some.
 for cur:=m.root;cur!=sourceTerminationEmptyListMap;cur=cur.init{
   equal,k:=SourceTypeEqual(key,cur.key);if !k{return no,false}
   if equal{return sourceoption.Some(cur.value),true}
 }
 return no,true
}
