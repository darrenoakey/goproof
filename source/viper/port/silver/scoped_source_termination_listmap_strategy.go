// Scala 2.13.18 immutable.ListMap and collection.MapOps, Apache 2.0.
// Source original Strategy.scala454–461 actual selected ListMap map.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTerminationListMapRewrite(m *sourceTerminationTypeListMap,skip func(any)(bool,bool),next func(Node)(Node,bool))(*sourceTerminationTypeListMap,bool){
 if !sourceTerminationListMapKnown(m)||skip==nil||next==nil{return nil,false}
 // Original MapOps.map via ListMap.from View.Map: actual new builder
 // then original ListMap iterator (complete reversed binding List),
 // each mapped tuple before independent builder add.
 builder:=&sourceTerminationListMapBuilder{underlying:sourceTerminationEmptyListMap}
 pairs,k:=sourceTerminationListMapIter(m.root);if !k{return nil,false}
 if !sourcewriterlist.Forall(pairs,func(p *ScopedSourceTypeBinding)bool{
    if !p.known(){return false}
    excluded,k:=skip(p);if !k{return false}
    if excluded{return builder.add(p)}
    // Original tuple recursion independently key then value, fresh
    // tuple returned to actual ListMap builder.
    l,k:=next(p.key);if !k{return false};key,k:=l.(*TypeVar);if !k{return false}
    r,k:=next(p.value);if !k{return false};value,k:=r.(Type);if !k{return false}
    return builder.add(NewScopedSourceTypeBinding(key,value))
 }){return nil,false}
 return sourceTerminationListMapResult(builder)
}
func sourceTerminationListMapCount(x *sourceTerminationTypeListMap)(int32,bool){
 if !sourceTerminationListMapKnown(x){return 0,false}
 var n int32
 for cur:=x.root;cur!=sourceTerminationEmptyListMap;cur=cur.init{
    if !sourceTerminationListMapNodeKnown(cur){return 0,false};n++
 }
 return n,true
}
func sourceTerminationListMapEqual(a,b *sourceTerminationTypeListMap)(bool,bool){
 if !sourceTerminationListMapKnown(a)||!sourceTerminationListMapKnown(b){return false,false}
 // Original Map.equals reference first, including canonical empty.
 if a.root==b.root{return true,true}
 left,k:=sourceTerminationListMapCount(a);if !k{return false,false}
 right,k:=sourceTerminationListMapCount(b);if !k{return false,false}
 if left!=right{return false,true}
 pairs,k:=sourceTerminationListMapIter(a.root);if !k{return false,false}
 known:=true
 equal:=sourcewriterlist.Forall(pairs,func(p *ScopedSourceTypeBinding)bool{
    // Actual generic Map.equals forall tuple, getOrElse by-name
    // default uses actual ListMap.get fresh Some only when found.
    v,k:=sourceTerminationListMapGet(b,p.key);if !k{known=false;return false}
    if v.IsEmpty(){return sourceMixedMapDefaultSentinelFn()==any(p.value)}
    // Original right map value is universal equality receiver.
    same,k:=SourceTypeEqual(v.Get(),p.value);known=k;return k&&same
 })
 return equal,known
}
