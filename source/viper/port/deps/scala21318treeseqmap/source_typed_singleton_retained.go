// Technical retained singleton projection: no original lookup/iterator.
package scala21318treeseqmap
import "gobra-direct/viper/deps/scalachamp"
func(m SourceTypedTreeSeqMap[K,V]) SingletonRetained(same func(K,K)bool)(K,V,bool){
 var key K;var value V
 ordering,mapping,_,k:=m.fields();if !k||ordering==nil||ordering.kind!=orderTip||same==nil{return key,value,false}
 actual,binding,k:=scalachamp.SourceMapSingletonRetained(mapping)
 if !k||binding==nil||binding.ordinal!=ordering.ord||!same(actual,ordering.key){return key,value,false}
 return actual,binding.value,true
}
