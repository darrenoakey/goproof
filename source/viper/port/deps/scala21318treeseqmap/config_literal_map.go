// Selected Scala2.13.18 ArrowAssoc.-> and TreeSeqMap.apply/from/Builder
// actual witnessed String identities. Apache-2.0 original; publication held.
package scala21318treeseqmap
func SourceConfigPairFromWitness(key,value SourceTreeSeqKey,keyText,valueText string)(*ConfigPair,bool){
 if !SourceTreeSeqKeyMatches(key,keyText)||!SourceTreeSeqKeyMatches(value,valueText){return nil,false}
 // Original ArrowAssoc -> fresh Tuple2 retaining both actual source
 // String occurrences; no identity inferred from their text.
 pair:=&ConfigPair{key:key,value:value};pair.owner=pair;return pair,true
}
func SourceConfigLiteralMap(pairs ...*ConfigPair)(*ConfigTreeSeqMap,bool){
 if len(pairs)!=2&&len(pairs)!=3{return nil,false}
 for _,pair:=range pairs{if !pair.valid(){return nil,false}}
 // Original MapFactory.apply delegates from(varargs), actual nonMap
 // TreeSeqMap.from creates Builder before iteration/addOne/result.
 builder:=newConfigMapBuilder()
 for _,pair:=range pairs{builder.addOne(pair)}
 return builder.result(),true
}
