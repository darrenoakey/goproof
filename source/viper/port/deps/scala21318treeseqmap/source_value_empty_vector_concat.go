// Scala 2.13.18 TreeSeqMap concat actual Vector0 IterableOnce suffix.
package scala21318treeseqmap
import "gobra-direct/viper/deps/sourcewritervec"
func (m SourceValueTreeSeqMap) ConcatEmptyVector(items sourcewritervec.SourceWriterEffectVector[*SourceValueTreeSeqPair],emptyIterator func()bool)(SourceValueTreeSeqMap,bool){
 var no SourceValueTreeSeqMap
 ong,mng,ord,k:=m.fields();if !k||!items.Known()||items.Len()!=0||emptyIterator==nil{return no,false}
 ord=increment(ord)
 // Original suffix.iterator on Vector0 returns actual Vector.emptyIterator;
 // first hasNext false, no callback or fresh generic iterator.
 if !emptyIterator(){return no,false}
 owner:=&sourceValueTreeSeqOwner{ordering:ong,mapping:mng,ordinal:ord};owner.self=owner
 return SourceValueTreeSeqMap{positive:owner},true
}
